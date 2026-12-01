import P18.P14.Core

/-- usage: `lake exe emit_cnf_p14 OUT.cnf` — writes `dimacs (4 * nv) gcnf` for the instance P14. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | [out] =>
    IO.FS.writeFile out (P18.dimacs (4 * P14.nv) P14.gcnf)
    IO.println s!"wrote {out}: {P14.gcnf.length} clauses"
    return 0
  | _ =>
    IO.eprintln "usage: emit_cnf_p14 OUT.cnf"
    return 1
