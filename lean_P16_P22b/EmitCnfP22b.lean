import P18.P22b.Core

/-- usage: `lake exe emit_cnf_p22b OUT.cnf` — writes `dimacs (4 * nv) gcnf` for the instance P22b. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | [out] =>
    IO.FS.writeFile out (P18.dimacs (4 * P22b.nv) P22b.gcnf)
    IO.println s!"wrote {out}: {P22b.gcnf.length} clauses"
    return 0
  | _ =>
    IO.eprintln "usage: emit_cnf_p22b OUT.cnf"
    return 1
