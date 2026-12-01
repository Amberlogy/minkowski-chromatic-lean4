import P18.P20.Core
import P18.P24.Core

/-- usage: `lake exe emit_cnf_multi (20|24) OUT.cnf` — writes `dimacs (4 * nv) gcnf`. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["20", out] =>
    IO.FS.writeFile out (P18.dimacs (4 * P20.nv) P20.gcnf)
    IO.println s!"wrote {out}: {P20.gcnf.length} clauses"
    return 0
  | ["24", out] =>
    IO.FS.writeFile out (P18.dimacs (4 * P24.nv) P24.gcnf)
    IO.println s!"wrote {out}: {P24.gcnf.length} clauses"
    return 0
  | _ =>
    IO.eprintln "usage: emit_cnf_multi (20|24) OUT.cnf"
    return 1
