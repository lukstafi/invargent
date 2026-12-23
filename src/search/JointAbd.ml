(** Joint abduction across branches: the retry loop shared by the term host and
    the finite sorts (#349, R1).

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

type ('acc, 'st) attempt =
  | Solved of 'acc * 'st
  | Unsolved
  | Out_of_budget

type probe = Resolved | Inconclusive | Not_run

type stop = {
  sort : Defs.sort;
  fails : int;
  limit : int;
  probe : probe;
}

type signal = Timeout | Timeout_cleared | Failed

let run ?probe_unsolvable ~sort ~limit ~observe ~note ~taut ~cut ~attempt ~refuse
    ~discard ~validation init branches =
  let try_branch ~discard ~validation acc br =
    match attempt ~discard ~validation acc br with
    | Solved (acc, states) -> Some (acc, states)
    | Unsolved -> None
    | Out_of_budget -> note Timeout; None in
  let culprit = ref None and best_done = ref (-1) in
  let stop ~fails ~exhausted ~discarded br =
    let probe =
      if not (exhausted || discarded) then Not_run
      else
        let unsolvable br =
          match probe_unsolvable with
          | Some check ->
            (try check br with
             | (Out_of_memory | Stack_overflow | Sys.Break | Defs.Attempt_timeout
               | NumLogic.Unsorted_row _ | Fun.Finally_raised Defs.Attempt_timeout) as exn ->
               raise exn
             | _ -> false)
          | None ->
            (match attempt ~discard ~validation init br with
             | Unsolved -> true
             | Out_of_budget | Solved _ -> false
             | exception (Out_of_memory | Stack_overflow | Sys.Break | Defs.Attempt_timeout
               | NumLogic.Unsorted_row _ | Fun.Finally_raised Defs.Attempt_timeout as exn) ->
               raise exn
             | exception _ -> false) in
        if unsolvable br
        || Option.fold ~none:false ~some:(fun c -> c != br && unsolvable c) !culprit
        then Resolved else Inconclusive in
    (match probe with
     | Resolved -> note Timeout_cleared
     | Inconclusive when exhausted -> note Failed
     | Inconclusive | Not_run -> ());
    observe { sort; fails; limit; probe };
    raise (refuse !culprit) in
  let rec scan fails cuts acc states done_brs aside = function
    | [] ->
      let n = List.length done_brs in
      let best = n > !best_done in
      if best then best_done := n;
      revisit fails best cuts acc states done_brs aside
    | br :: rest ->
      match try_branch ~discard:cuts ~validation:states acc br with
      | Some (acc, states) -> scan fails cuts acc states (br :: done_brs) aside rest
      | None ->
        if fails > limit then
          stop ~fails ~exhausted:(rest <> [] || not (taut acc))
            ~discarded:(cuts != discard) br;
        scan (fails + 1) cuts acc states done_brs (br :: aside) rest
  and revisit fails best cuts acc states done_brs = function
    | [] -> acc
    | br :: rest as aside ->
      match try_branch ~discard:cuts ~validation:states acc br with
      | Some (acc, states) -> revisit fails best cuts acc states (br :: done_brs) rest
      | None ->
        if best then culprit := Some br;
        let taut = taut acc in
        if taut || fails > limit then
          stop ~fails ~exhausted:(not taut && fails > limit)
            ~discarded:(cuts != discard) br;
        scan (fails + 1) (cut acc :: cuts) init validation [] []
          (aside @ List.rev done_brs) in
  scan 0 discard init validation [] [] branches
