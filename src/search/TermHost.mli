(** The term host uses the constructor families from the typing environment
    to exclude phantom cases. *)

module Make
    (L : sig val sorts : Sort.packed list end)
    (Env : sig val phantom_family : Terms.cns_name -> Terms.cns_name list end) : Sort.HOST
