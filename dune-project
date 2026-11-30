(lang dune 3.0)

(name invargent)

(generate_opam_files true)

(source
 (github lukstafi/invargent))

(authors "Lukasz Stafiniak")

(license GPL-2.0-or-later)

(package
 (name invargent)
 (synopsis "Invariant generation as type inference with GADTs and existentials")
 (depends
  (ocaml
   (>= 5.0))
  num
  (ounit2 :with-test)))
