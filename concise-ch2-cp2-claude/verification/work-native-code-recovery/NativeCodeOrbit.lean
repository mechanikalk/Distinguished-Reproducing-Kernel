import NativeProfileSolution

/-! A finite restriction of the compact kernel 1 + ⟨x,y⟩, conjugate
linear in x. The two four-cycles are A r = (i^r,0) and
B r = (i^r,i^r). A shared nonzero coordinate contributes i^(s-r).
The labels unit, one t and two t mean 1, 1 + i^t and 1 + 2 i^t.
Only the B–B block has two shared nonzero coordinates. -/
set_option genInjectivity false
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit

inductive Phase where
  | p0
  | p1
  | p2
  | p3
  deriving DecidableEq

inductive Pt where
  | origin
  | A (r : Phase)
  | B (r : Phase)
  deriving DecidableEq

inductive Val where
  | unit
  | one (r : Phase)
  | two (r : Phase)
  deriving DecidableEq

def next : Phase → Phase
  | .p0 => .p1
  | .p1 => .p2
  | .p2 => .p3
  | .p3 => .p0

def relative : Phase → Phase → Phase
  | .p0, s => s
  | .p1, s => next (next (next s))
  | .p2, s => next (next s)
  | .p3, s => next s

def K : Pt → Pt → Val
  | .origin, _ => .unit
  | _, .origin => .unit
  | .A r, .A s => .one (relative r s)
  | .A r, .B s => .one (relative r s)
  | .B r, .A s => .one (relative r s)
  | .B r, .B s => .two (relative r s)

def zeroVal : Val := .one .p2

def Q (x y : Pt) := K x y = zeroVal

def turn : Pt → Pt
  | .origin => .origin
  | .A r => .A (next r)
  | .B r => .B (next r)

/-- The table action v ↦ 1 + i (v − 1). -/
def rotate : Val → Val
  | .unit => .unit
  | .one r => .one (next r)
  | .two r => .two (next r)

#print axioms instDecidableEqPhase
#print axioms instDecidableEqPt
#print axioms instDecidableEqVal
#print axioms K
#print axioms Q
#print axioms turn
#print axioms rotate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit
