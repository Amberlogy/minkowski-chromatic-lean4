import P18.P16.Core

/-- usage: `lake exe emit_cnf_p16 OUT.cnf` — writes `dimacs (4 * nv) gcnf` for the instance P16. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | [out] =>
    IO.FS.writeFile out (P18.dimacs (4 * P16.nv) P16.gcnf)
    IO.println s!"wrote {out}: {P16.gcnf.length} clauses"
    return 0
  | _ =>
    IO.eprintln "usage: emit_cnf_p16 OUT.cnf"
    return 1
