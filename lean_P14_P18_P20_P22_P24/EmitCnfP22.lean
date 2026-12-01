import P18.P22.Core

/-- usage: `lake exe emit_cnf_p22 OUT.cnf` — writes `dimacs (4 * nv) gcnf` for the instance P22. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | [out] =>
    IO.FS.writeFile out (P18.dimacs (4 * P22.nv) P22.gcnf)
    IO.println s!"wrote {out}: {P22.gcnf.length} clauses"
    return 0
  | _ =>
    IO.eprintln "usage: emit_cnf_p22 OUT.cnf"
    return 1
