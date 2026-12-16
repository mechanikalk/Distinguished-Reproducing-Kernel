import RangeCover
import RangeReach


set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus Times)
open PencilMoves (product_axis zero_axis)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)

variable {X : Type} {Q : X → X → Prop} {K L : X → X → X → Prop}
variable {e f o x y z a b c d r s t u v m w : X}

open Growth Release Temperature

open NativeIncidencePlane (Power Numeral)
variable {i j : Nat} {h k l : X}

variable {S T : X → Prop} {q g i' j' : X} {n : Nat}

/-- Include all points below some label in S in the five-entry order. -/
def Hull (K : X → X → X → Prop) (S : X → Prop) (x : X) : Prop :=
  ∃ m, S m ∧ Precedes K x m

/-- Nonempty fixed sets of the update followed by radial closure.
    Equality here and below is pointwise. -/
def Fixed (K : X → X → X → Prop) (S : X → Prop) : Prop :=
  (∃ x, S x) ∧ ∀ x, S x ↔ Hull K (Growth.Step K S) x

/-- The raw update has distinct nonempty fixed sets in the same geometry.
    Indeed even the range of the table omits the second axis mark. -/
theorem raw (law : ReturnsAt K e f o) :
    (∀ x, Growth.Step K (fun _ => True) x ↔ True) ∧
    ∃ S : X → Prop, S e ∧ ¬ S f ∧ ∀ x, Growth.Step K S x ↔ S x := by
  have p := (geometry law).1
  refine ⟨fun _ => ⟨fun _ => trivial,fun _ => .inl trivial⟩,fun x => ∃ y z, K y z x,
    ⟨o,o,law.1.1 o⟩,?_,?_⟩
  · rintro ⟨y,z,k⟩
    have fo := p.silent (paired_output law k) p.high
    exact p.upright (fo.symm ▸ p.origin)
  intro x
  exact ⟨fun h => h.elim id (fun ⟨y,z,_,_,k⟩ => ⟨y,z,k⟩),fun h => .inl h⟩

theorem fixed_iff (law : ReturnsAt K e f o) :
    Fixed K S ↔ (∃ x, S x) ∧ (∀ x y, S y → Precedes K x y → S x) ∧
      ∀ x y z, S x → S y → K x y z → S z := by
  constructor
  · rintro ⟨inh,ret⟩
    exact ⟨inh,fun x y sy xy => (ret x).mpr ⟨y,.inl sy,xy⟩,
      fun x y z sx sy k => (ret z).mpr ⟨z,.inr ⟨x,y,sx,sy,k⟩,reflexive law z⟩⟩
  rintro ⟨inh,down,out⟩
  refine ⟨inh,fun x => ⟨fun sx => ⟨x,.inl sx,reflexive law x⟩,?_⟩⟩
  rintro ⟨y,old|⟨a,b,sa,sb,k⟩,xy⟩
  · exact down x y old xy
  exact down x y (out a b y sa sb k) xy

theorem full (law : ReturnsAt K e f o) : Fixed K (fun _ => True) :=
  (fixed_iff law).mpr ⟨⟨o,trivial⟩,fun _ _ _ _ => trivial,fun _ _ _ _ _ _ => trivial⟩

theorem contains (law : ReturnsAt K e f o) (fix : Fixed K S) (n : Nat) :
    ∀ x, Hull K (Growth.Stage K n) x → S x := by
  obtain ⟨⟨y,sy⟩,down,out⟩ := (fixed_iff law).mp fix
  have old (j : Nat) : ∀ x, Growth.Stage K j x → S x := by
    induction j with
    | zero =>
      intro x sx
      exact down x y sy ((least law).mpr sx y)
    | succ j ih =>
      intro x sx
      change Growth.Step K (Growth.Stage K j) x at sx
      rcases sx with prev|⟨a,b,sa,sb,k⟩
      · exact ih x prev
      exact out a b x (ih a sa) (ih b sb) k
  rintro x ⟨m,sm,xm⟩
  exact down x m (old n m sm) xm

#print axioms Hull
#print axioms Fixed
#print axioms raw
#print axioms fixed_iff
#print axioms full
#print axioms contains
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range
