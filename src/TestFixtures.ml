let example_path name =
  let path = "./examples/" ^ name in
  if Sys.file_exists (path ^ ".gadt") then path else "../examples/" ^ name
