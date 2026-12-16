import OrbitEntry

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l j' q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace ExtensionTest
open OrbitTest
open SymmetryTest
open RankTest
open MotionTest
open ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

open NativeIncidenceDiagram (IntegerTerm PointNear)

/- The digit test is available prior to completeness.  Its Boolean
   value only inspects integer terms in the printed samples. -/
theorem integer_drawing (h : Basis.Basic Q e f i) (t : IntegerTerm) :
    ∃ x, IntegerTerm.Draw Q e f t x := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨o,ho⟩ := r.origin
  have axis {t : IntegerTerm} {x} (d : t.Draw Q e f x) :=
    h.signed_axis (h.int_literal d)
  induction t with
  | lit z => exact h.literal z
  | nat n => exact h.number n
  | one => exact ⟨e,rfl⟩
  | neg _ ih =>
    obtain ⟨x,dx⟩ := ih
    obtain ⟨_,add⟩ := p.solve ho (axis dx) (zero_axis ho)
    exact ⟨_,_,dx,_,ho,add⟩
  | add _ _ l m | mul _ _ l m | sub _ _ l m =>
    obtain ⟨_,dx⟩ := l
    obtain ⟨_,dy⟩ := m
    first
    | obtain ⟨_,add⟩ := p.sum_exists ho (axis dx) (axis dy)
      exact ⟨_,_,dx,_,dy,add⟩
    | obtain ⟨_,mul⟩ := p.product_exists r s (axis dx) (axis dy)
      exact ⟨_,_,dx,_,dy,mul⟩
    | obtain ⟨_,sub⟩ := p.solve ho (axis dy) (axis dx)
      exact ⟨_,_,dx,_,dy,sub⟩

theorem positive_digits (h : Basis.Basic Q e f i) {A : Nat × Nat}
    (g : PairReading Q e f A x) : PositiveMark Q e f x ↔ A.2<A.1 := by
  obtain ⟨u,v,du,dv,sum⟩ := g
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨o,ho⟩ := r.origin
  constructor
  · rintro ⟨n,num⟩
    obtain ⟨_,dn,add⟩ := h.numeral_add dv num
    have tag := (Axis.numeral_iff h.frame du dn).mp (p.single ho sum add)
    rw [tag]
    exact Nat.succ_le_succ (Nat.le_add_right _ _)
  intro lt
  obtain ⟨_,dy,_,dz,le⟩ := (Basis.order_iff h A.2 A.1).mpr (Nat.le_of_lt lt)
  obtain rfl := (Axis.numeral_iff h.frame dv dy).mpr rfl
  obtain rfl := (Axis.numeral_iff h.frame du dz).mpr rfl
  rcases le with eq|⟨n,w,dw,s⟩
  · exact False.elim (Nat.ne_of_lt lt ((Axis.numeral_iff h.frame dv du).mp eq))
  exact ⟨n,p.cancel ho s sum ▸ dw⟩

theorem integer_less (h : Basis.Basic Q e f i) (s t : IntegerTerm) :
    IntegerTerm.Less Q e f s t ↔
      (integer_pair (.sub t s)).2 < (integer_pair (.sub t s)).1 := by
  constructor
  · rintro ⟨u,ds,v,dt,n,x,dn,sum⟩
    have d : IntegerTerm.Draw Q e f (.sub t s) x := ⟨v,dt,u,ds,sum⟩
    exact (positive_digits h (h.read d)).mp ⟨n,dn⟩
  obtain ⟨_,d⟩ := integer_drawing h (.sub t s)
  intro lt
  obtain ⟨n,dn⟩ := (positive_digits h (h.read d)).mpr lt
  obtain ⟨_,dt,_,ds,sum⟩ := d
  exact ⟨_,ds,_,dt,_,_,dn,sum⟩

theorem decidable_thresholds (h : Basis.Basic Q e f i) (C : Nat → GaussianCode) :
    ∃ u : Nat → Bool, ∀ n, u n=false ↔ PointNear Q e f (C n) ⟨0,0,0⟩ n := by
  have d (s t : IntegerTerm) : Decidable (IntegerTerm.Less Q e f s t) :=
    decidable_of_iff _ (integer_less h s t).symm
  have q (n : Nat) : Decidable (PointNear Q e f (C n) ⟨0,0,0⟩ n) := d _ _
  refine ⟨fun n => @ite _ (PointNear Q e f (C n) ⟨0,0,0⟩ n) (q n) false true,?_⟩
  intro n
  letI := q n
  refine ⟨fun bad => ?_, fun v => if_pos v⟩
  exact (Decidable.byContradiction fun no =>
    Bool.noConfusion ((show (true : Bool) = true from rfl).trans ((if_neg no).symm.trans bad)))

#print axioms integer_drawing
#print axioms positive_digits
#print axioms integer_less
#print axioms decidable_thresholds
end ExtensionTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
