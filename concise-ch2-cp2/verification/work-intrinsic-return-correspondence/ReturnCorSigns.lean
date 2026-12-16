import ReturnCorRoots

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

variable {L : X → X → X → Prop}
variable {s n g : X}

variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

variable {Z : Type} {P : Z → Z → Prop} {i' j' o' : Z}
variable {G : X → Z → Prop} {H : Y → Z → Prop}


variable {W : X → Y → Prop} {z₁ z₂ u₁ v₁ w₁ x₁ y₁ r₁ : X}
variable {z₁' z₂' u₁' v₁' w₁' x₁' y₁' r₁' j'₁ : Y}
/-- An opposite pair converts the sign of a sum into a comparison of squares. -/
theorem cor_balance (s : Start Q e f o) (pa : SquareValue Q e f a)
    (pn : SquareValue Q e f n) (bn : Plus Q e f b n o)
    (aa : Times Q e f a a x) (bb : Times Q e f b b y) (sum : Plus Q e f a b u) :
    SquareValue Q e f u ↔ NormBelow Q e f y x := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  have bu := g.commute p.origin sum
  have un := add_chain p (g.commute p.origin bn) bu
    (g.commute p.origin (g.plus_zero (product_axes aa).1 p.origin))
  exact (cor_gap p un).symm.trans
    (Range.sq_order p s.from_contact (cx_ab s) pn pa (cx_negative_mul p bn bn bb) aa).symm

/-- With signs of both terms known on both sides, only the ordering of
    the two squares is needed to transport the sign of their sum. -/
theorem cor_sign_sum (h : cor_roots Q e f) (s : Start Q e f o)
    (k : cor_roots R E F) (t : Start R E F O)
    (ra : Adjoint Q e f a a) (rb : Adjoint Q e f b b)
    (rc : Adjoint R E F a' a') (rd : Adjoint R E F b' b')
    (pa : SquareValue Q e f a ↔ SquareValue R E F a')
    (pb : SquareValue Q e f b ↔ SquareValue R E F b')
    (aa : Times Q e f a a x) (bb : Times Q e f b b y)
    (cc : Times R E F a' a' x') (dd : Times R E F b' b' y')
    (ab : NormBelow Q e f x y ↔ NormBelow R E F x' y')
    (ba : NormBelow Q e f y x ↔ NormBelow R E F y' x')
    (sum : Plus Q e f a b u) (val : Plus R E F a' b' u')
    (pos : SquareValue Q e f u) : SquareValue R E F u' := by
  have p := s.1.spine
  have q := t.1.spine
  have g := Seed.moves p.incidence p.moves
  have w := Seed.moves q.incidence q.moves
  have either : SquareValue Q e f a ∨ SquareValue Q e f b := by
    rcases cor_sign h s ra with l|⟨i,ai,pi⟩
    · exact .inl l
    have au := add_chain p (g.commute p.origin ai) sum
      (g.commute p.origin (g.plus_zero rb.1 p.origin))
    exact .inr (square_sum p s.from_contact pi pos au)
  rcases either with l|r
  · rcases cor_sign k t rd with r|⟨j,bj,pj⟩
    · exact square_sum q t.from_contact (pa.mp l) r val
    rcases cor_sign h s rb with r|⟨i,bi,pi⟩
    · exact square_sum q t.from_contact (pa.mp l) (pb.mp r) val
    exact (cor_balance t (pa.mp l) pj bj cc dd val).mpr
      (ba.mp ((cor_balance s l pi bi aa bb sum).mp pos))
  rcases cor_sign k t rc with l|⟨j,aj,pj⟩
  · exact square_sum q t.from_contact l (pb.mp r) val
  rcases cor_sign h s ra with l|⟨i,ai,pi⟩
  · exact square_sum q t.from_contact (pa.mp l) (pb.mp r) val
  exact (cor_balance t (pb.mp r) pj aj dd cc (w.commute q.origin val)).mpr
    (ab.mp ((cor_balance s r pi ai bb aa (g.commute p.origin sum)).mp pos))

#print axioms cor_balance
#print axioms cor_sign_sum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
