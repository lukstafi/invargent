let fixture_dir dir probe =
  let local = Filename.concat "." dir in
  if Sys.file_exists (Filename.concat local probe) then local
  else Filename.concat ".." dir

let fixture_path ?(check_file=false) dir name =
  let probe = if check_file then name ^ ".gadt" else "" in
  Filename.concat (fixture_dir dir probe) name

let example_path = fixture_path ~check_file:true "examples"
