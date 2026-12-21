(** Sampling profiler armed by [INVARGENT_PROFILE].

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

(** Read-only handle to a running profiler session. *)
type t

(** [install_from_env ()] arms the profiler when [INVARGENT_PROFILE] is set in
    the environment, returning [Some handle] so callers can observe sampling
    progress. Every 10 ms of CPU time a [SIGPROF] tick records the OCaml call
    stack, and normal exit, [SIGINT], or [SIGTERM] prints the tables to
    [stderr]. Call at most once per process. Returns [None] when
    [INVARGENT_PROFILE] is unset. *)
val install_from_env : unit -> t option

(** [depth h] is the active raw-frame capture limit. *)
val depth : t -> int

(** [ticks h] is the number of [SIGPROF] samples recorded so far. *)
val ticks : t -> int

(** [at_limit h] is the number of samples that reached [depth h] raw frames. *)
val at_limit : t -> int

(** [folded_count h] is the number of distinct folded stacks recorded so far,
    or [0] when [INVARGENT_PROFILE_FOLDED] is not ["1"]. *)
val folded_count : t -> int
