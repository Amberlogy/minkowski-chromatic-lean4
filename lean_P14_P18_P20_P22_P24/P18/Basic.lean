/-
Computable core (no Mathlib): exact arithmetic in Z[α], α = 2cos(π/9), the
unit-distance test for the regular 18-gon norm, and the 4-colouring CNF.
-/
import P18.Data

namespace P18

/-- The element `a + b α + c α²` of `Z[α]`, where `α = 2cos(π/9)` and `α³ = 3α + 1`. -/
structure A3 where
  a : Int
  b : Int
  c : Int
deriving DecidableEq, Repr

namespace A3

def zero : A3 := ⟨0, 0, 0⟩
def add (x y : A3) : A3 := ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩
def sub (x y : A3) : A3 := ⟨x.a - y.a, x.b - y.b, x.c - y.c⟩
def smul (k : Int) (x : A3) : A3 := ⟨k * x.a, k * x.b, k * x.c⟩
/-- `(a + bα + cα²) α = c + (a + 3c) α + b α²`. -/
def mulα (x : A3) : A3 := ⟨x.c, x.a + 3 * x.c, x.b⟩
def isZero (x : A3) : Bool := x.a == 0 && x.b == 0 && x.c == 0

end A3

/-- `Dtab[m] = 2cos(mπ/9)` for `m < 18`. -/
def Dtab : List A3 :=
  [⟨2, 0, 0⟩, ⟨0, 1, 0⟩, ⟨-2, 0, 1⟩, ⟨1, 0, 0⟩, ⟨2, 1, -1⟩, ⟨-2, -1, 1⟩, ⟨-1, 0, 0⟩,
   ⟨2, 0, -1⟩, ⟨0, -1, 0⟩, ⟨-2, 0, 0⟩, ⟨0, -1, 0⟩, ⟨2, 0, -1⟩, ⟨-1, 0, 0⟩, ⟨-2, -1, 1⟩,
   ⟨2, 1, -1⟩, ⟨1, 0, 0⟩, ⟨-2, 0, 1⟩, ⟨0, 1, 0⟩]

/-- `D m = 2cos(mπ/9)` for every integer `m`. -/
def D (m : Int) : A3 := Dtab.getD (m % 18).toNat A3.zero

/-- `E k j = D (j - k) + D (j - k - 1)`. -/
def Ek (k j : Nat) : A3 := (D ((j : Int) - k)).add (D ((j : Int) - k - 1))

/-- Coordinates of a point in the basis `1, ζ, …, ζ⁵`, `ζ = exp(iπ/9)`. -/
def coord (S : List Int) (j : Nat) : Int := S.getD j 0

/-- `M k S = 2 sc L_k(S / sc)` in `Z[α]`, where `L_k` is the support functional of side `k`. -/
def Mk (k : Nat) (S : List Int) : A3 :=
  (((((A3.smul (coord S 0) (Ek k 0)).add (A3.smul (coord S 1) (Ek k 1))).add
    (A3.smul (coord S 2) (Ek k 2))).add (A3.smul (coord S 3) (Ek k 3))).add
    (A3.smul (coord S 4) (Ek k 4))).add (A3.smul (coord S 5) (Ek k 5))

/-- Scale of the stored coordinates: a stored vector `S` is the point `S / sc`. -/
def sc : Int := 3

/-- `2 sc h = sc (2 + α)`, where `h = 1 + cos(π/9)` is the support value of every side. -/
def target : A3 := ⟨2 * sc, sc, 0⟩

/-- Sufficient test for `0 ≤ a + bα + cα²`, using `alphaLo < α 2^prec < alphaHi`. -/
def nonnegB (x : A3) : Bool :=
  let P : Int := (Data.pw : Nat)
  let L : Int := (Data.alphaLo : Nat)
  let H : Int := (Data.alphaHi : Nat)
  decide (0 ≤ x.a * (P * P) + x.b * P * (if 0 ≤ x.b then L else H) +
    x.c * (if 0 ≤ x.c then L * L else H * H))

/-- `S / sc` has P₁₈-norm exactly 1: every side value `≤ h`, and some side value `= h`. -/
def unitB (S : List Int) : Bool :=
  (List.range 18).all (fun k => nonnegB (target.sub (Mk k S))) &&
  (List.range 18).any (fun k => (target.sub (Mk k S)).isZero)

def subL (T S : List Int) : List Int := (List.range 6).map (fun j => coord T j - coord S j)

def edgeB (pts : List (List Int)) (edges : List (Nat × Nat)) : Bool :=
  edges.all (fun e => unitB (subL (pts.getD e.2 []) (pts.getD e.1 [])))

/-! ### CNF -/

/-- DIMACS variable "vertex `i` has colour `c`". -/
def var (i c : Nat) : Int := (4 * i + c + 1 : Nat)

def vertexClauses (i : Nat) : List (List Int) :=
  [[var i 0, var i 1, var i 2, var i 3],
   [-var i 0, -var i 1], [-var i 0, -var i 2], [-var i 0, -var i 3],
   [-var i 1, -var i 2], [-var i 1, -var i 3], [-var i 2, -var i 3]]

def edgeClauses (e : Nat × Nat) : List (List Int) :=
  (List.range 4).map (fun c => [-var e.1 c, -var e.2 c])

/-- Vertex clauses, then `fixed[c]` gets colour `c`, then edge clauses (as `graph.py cnf_text`). -/
def cnf (nv : Nat) (edges : List (Nat × Nat)) (fixed : List Nat) : List (List Int) :=
  (List.range nv).flatMap vertexClauses ++
  (fixed.zipIdx.map (fun p => [var p.1 p.2])) ++
  edges.flatMap edgeClauses

def dimacs (nvars : Nat) (F : List (List Int)) : String :=
  s!"p cnf {nvars} {F.length}\n" ++
  String.join (F.map (fun C => String.join (C.map (fun l => toString l ++ " ")) ++ "0\n"))

def litTrue (τ : Nat → Bool) (l : Int) : Bool :=
  if 0 < l then τ l.toNat else !τ (-l).toNat

/-- Satisfiability of a CNF in the usual DIMACS semantics. -/
def Sat (F : List (List Int)) : Prop :=
  ∃ τ : Nat → Bool, ∀ C ∈ F, ∃ l ∈ C, litTrue τ l = true

/-! ### The instance G₉ -/

def nv : Nat := 612
def tri : List Nat := [525, 582, 610]
def g9cnf : List (List Int) := cnf nv Data.edges tri

end P18
