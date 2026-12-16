import ReturnCutReciprocal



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


variable {L A B : X → X → X → Prop} {s s' : Bool}

/-- The product of opposite readings must act as a unit on each of
    those readings. Neither division nor a convention at zero occurs
    in this test. The candidate need not be single-valued. -/
def kc_product (K L : X → X → X → Prop) (e o : X) :=
  (∀ x y, ∃ z, L x y z) ∧
  ∀ x y z, L x y z → ∃ a d u, IntrinsicSum (Links K) x a o ∧ K a y d ∧
    Projective.times (Links K) e d z u ∧
    Projective.times (Links K) e u d d ∧ Projective.times (Links K) e u z z

theorem kc_cancel (p : Spine Q e f o) (d z : X) :
    (∃ u, Projective.times Q e d z u ∧
      Projective.times Q e u d d ∧ Projective.times Q e u z z) ↔
    (Origin Q d ∧ Origin Q z) ∨ Projective.inverse Q e d z := by
  have mul := p.incidence.projective_times p.moves
  constructor
  · rintro ⟨u,dz,ud,uz⟩
    have prod := (mul _ _ _).mp dz
    obtain ⟨rd,rz⟩ := product_axes prod
    rcases p.split rd with zd|nd
    · have eq := p.pin zd
      subst d
      obtain rfl := p.incidence.rays.single prod (p.times_zero_left rz)
      have eqz := p.incidence.rays.single ((mul _ _ _).mp uz) (p.times_zero_left rz)
      exact .inl ⟨p.origin,eqz.symm ▸ p.origin⟩
    have eq := p.cancel_right nd ((mul _ _ _).mp ud) (p.unit_left rd)
    exact .inr (eq ▸ dz)
  rintro (⟨zd,zz⟩|inv)
  · have eq := p.pin zd
    have eq' := p.pin zz
    subst d
    subst z
    have zero := (mul _ _ _).mpr (p.times_zero_left (zero_axis p.origin))
    exact ⟨_,zero,zero,zero⟩
  obtain ⟨rd,rz⟩ := product_axes ((mul _ _ _).mp inv)
  exact ⟨e,inv,(mul _ _ _).mpr (p.unit_left rd),(mul _ _ _).mpr (p.unit_left rz)⟩

/-- Even a multi-valued candidate passing the two product tests must
    give exactly the reciprocal partner at every position. -/
theorem kc_product_iff (r : ReturnsAt K e f o) :
    kc_product K L e o ↔ Partners K L e f o := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  have test := (kc_reciprocal r).mp (nx_partner r)
  constructor
  · rintro ⟨total,rule⟩
    have sub (x y z) (l : L x y z) : Dual (Links K) e false x y z := by
      obtain ⟨a,d,u,xa,cell,prod⟩ := rule x y z l
      exact (test x y z).mpr ⟨a,d,xa,cell,(kc_cancel p d z).mp ⟨u,prod⟩⟩
    apply (kc_reciprocal r).mpr
    intro x y z
    refine ⟨fun l => (test x y z).mp (sub x y z l),?_⟩
    intro trial
    obtain ⟨w,out⟩ := total x y
    obtain ⟨_,_,_,single⟩ := dual_value p anc ab false x y
    exact ((single w (sub x y w out)).trans (single z ((test x y z).mpr trial)).symm) ▸ out
  intro du
  refine ⟨du.2.1,?_⟩
  intro x y z l
  obtain ⟨a,d,xa,cell,flip⟩ := (kc_reciprocal r).mp du x y z |>.mp l
  obtain ⟨u,prod⟩ := (kc_cancel p d z).mpr flip
  exact ⟨a,d,u,xa,cell,prod⟩

#print axioms kc_product
#print axioms kc_cancel
#print axioms kc_product_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
