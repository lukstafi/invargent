(** Cyclic-value invariant strategies and numeric cycle guards (#24).

    All cyclic-value algorithms live here and plug into {!Infer.infer_prog}
    as outermost {!Proposer} layers. Clearing {!enabled} (CLI [-no_cycles])
    switches off the entire module while leaving general acyclic numeric
    alias opening intact in {!Infer}.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

(** Master switch for cyclic-value strategies (default [true], cleared by
    [-no_cycles]). *)
val enabled : bool ref

(** Run [f] with {!enabled} set to [false], restoring it afterwards. *)
val without : (unit -> 'a) -> 'a

type cycle_domain =
  | Outside_directions
  | Empty_cycle
  | Cycle_guard of NumDefs.formula

(** A recursive data value with affine field indices. Project a common
    inductive bound for each live guard direction when its pullbacks fit. *)
val affine_cycle_guard :
  params:Defs.var_name list -> guard:NumDefs.formula ->
  fields:NumDefs.term list list -> Defs.loc -> cycle_domain

(** Infer the greatest public domain when a finite frontier of necessary
    word guards closes. *)
val word_cycle_guard :
  params:Defs.var_name list -> guard:NumDefs.formula ->
  fields:NumDefs.term list list -> Defs.loc -> cycle_domain

(** Replay a direct constructor against the cells of a proposed recursive
    scheme. *)
val replay_cycle :
  params:Defs.var_name list -> guard:NumDefs.formula ->
  fields:NumDefs.term list list -> NumDefs.formula -> Defs.loc -> bool

(** If a cyclic scheme's domain is a quadratic or planar fold certified for
    [(params, guard, fields)], return the tight-opening definitions of its
    hidden indices in dependency order. *)
val cycle_fold_opening :
  params:Defs.var_name list -> guard:NumDefs.formula ->
  fields:NumDefs.term list list -> NumDefs.formula -> Defs.loc ->
  (Defs.var_name * NumLinear.opening_def) list option

(** Enlarge a certified cone by exact field preimages until it covers the
    caller domains. *)
val caller_cycle_guard :
  params:Defs.var_name list -> guard:NumDefs.formula ->
  fields:NumDefs.term list list -> demands:NumDefs.formula list ->
  Defs.loc -> NumDefs.formula option

(** Recognize a folded scheme that a plain alias can reuse verbatim. *)
val is_folded_domain :
  params:Defs.var_name list -> NumDefs.formula -> Defs.loc -> bool

(** Greatest polyhedral domain for a recovered finite planar group or an
    infinite group at fixed slack. *)
val exact_planar_cycle_guard :
  params:Defs.var_name list -> guard:NumDefs.formula ->
  fields:NumDefs.term list list -> Defs.loc -> NumDefs.formula option

(** Construct a private folded domain for an expanding planar norm or a
    quadratic guard orbit. *)
val folded_caller_guard :
  params:Defs.var_name list -> guard:NumDefs.formula ->
  fields:NumDefs.term list list -> demands:NumDefs.formula list ->
  Defs.loc -> NumDefs.formula option

(** Private component bounds and field obligations for a checked spectral
    scheme. *)
val spectral_cycle_guard :
  params:Defs.var_name list -> guard:NumDefs.formula ->
  fields:NumDefs.term list list -> Defs.loc ->
  (NumDefs.formula * NumDefs.formula) option

val join_cycle_guards :
  params:Defs.var_name list -> fields:NumDefs.term list list ->
  old:NumDefs.formula -> guard:NumDefs.formula -> bounds:NumDefs.formula ->
  future:NumDefs.formula -> Defs.loc -> NumDefs.formula option

(** Whether a normalized program contains a toplevel direct constructor cycle
    that {!layers} handles (an inferred direct cycle, or a written direct cycle
    without [test] items whose written scheme passes {!replay_cycle}).
    Tracks constructor declarations in program order without mutating or
    requiring {!val:Terms.sigma}. *)
val program_has_direct_cycle : Infer.program -> bool

(** Outermost {!Proposer} layers for cyclic values and cyclic alias reuse.
    Returns [[]] when [!enabled] is [false]. *)
val layers : unit -> (Infer.problem, Infer.answer) Proposer.layer list
