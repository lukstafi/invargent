let () =
  ignore (Profile.install_from_env ());
  InvarGenT.main ()
