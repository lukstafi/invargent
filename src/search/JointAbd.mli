(** Joint abduction across branches: the retry loop shared by the term host and
    the finite sorts (#349, R1).

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

(** The result of solving one branch on top of a partial answer. *)
type ('acc, 'st) attempt =
  | Solved of 'acc * 'st
  | Unsolved  (** A clean refusal within the budget. *)
  | Out_of_budget  (** The branch's candidate budget ran out. *)

(** What the failure probe found when the loop stopped. *)
type probe =
  | Resolved  (** The stopped branch or the culprit has no answer even from the
                  initial accumulator, so the refusal stands on its own. *)
  | Inconclusive  (** The probe found an answer or ran out of budget. *)
  | Not_run  (** The stop was neither exhausted nor after a cut. *)

(** The loop's stop, reported to the observer before the refusal is raised. *)
type stop = {
  sort : Defs.sort;
  fails : int;
  (** Failed attempts counted before the stopping attempt: the count the
      limit test compares with [limit]. The stopping attempt is not counted. *)
  limit : int;  (** The configured fail limit. *)
  probe : probe;
}

(** The loop's decisions about diagnostics, in the order it takes them. Each
    caller maps them to its own sort's fields of {!Defs.solver_flags}. *)
type signal =
  | Timeout  (** An attempt ran out of budget. *)
  | Timeout_cleared  (** A clean probe showed the budget did not cause the refusal. *)
  | Failed  (** The fail limit was exhausted and the probe was inconclusive. *)

(** Exceptions that a probe reads as an inconclusive answer:
    [NumDefs.Projection_limit] and [NumDefs.Coefficient_overflow], the limits of
    the numeric solver. They are the only ones an attempt raises when it cannot
    decide a branch. Any other exception ends the whole search, as the end of a
    budget or a timeout does, or reveals a bug, so it escapes the probe
    (#1293). *)
val leaves_undecided : exn -> bool

(** [run ?probe_unsolvable ~sort ~limit ~observe ~note ~taut ~cut ~attempt
    ~refuse ~discard ~validation init branches] solves [branches] jointly from
    [init].

    It scans the branches in order, setting aside each one that fails, then
    revisits the aside branches. When a revisit fails, it cuts the accumulated
    answer ([cut]), adds it to the discards, and restarts from [init] over the
    aside branches followed by the solved ones. It stops once more than
    [limit] attempts have failed, or when a revisit fails on a tautological
    answer. At a stop that is exhausted or follows a cut, it probes the stopped
    branch, then the culprit (the branch whose revisit failed after the longest
    run of solved branches), using [probe_unsolvable] when supplied or by
    running [attempt] from [init] with the original discards and validation.
    Then it calls [observe] and raises [refuse culprit].

    The probe does not report its own budget stops, and every exception escapes
    it except those of {!leaves_undecided}. *)
val run :
  ?probe_unsolvable:('br -> bool) ->
  sort:Defs.sort ->
  limit:int ->
  observe:(stop -> unit) ->
  note:(signal -> unit) ->
  taut:('acc -> bool) ->
  cut:('acc -> 'd) ->
  attempt:(discard:'d list -> validation:'st -> 'acc -> 'br -> ('acc, 'st) attempt) ->
  refuse:('br option -> exn) ->
  discard:'d list ->
  validation:'st ->
  'acc -> 'br list -> 'acc
