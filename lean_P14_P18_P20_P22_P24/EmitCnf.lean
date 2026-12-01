import P18.Basic

/-- usage: `lake exe emit_cnf OUT.cnf` — writes `dimacs (4 * nv) g9cnf`. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | [out] =>
    IO.FS.writeFile out (P18.dimacs (4 * P18.nv) P18.g9cnf)
    IO.println s!"wrote {out}: {P18.g9cnf.length} clauses"
    return 0
  | _ =>
    IO.eprintln "usage: emit_cnf OUT.cnf"
    return 1
