import ReturnProjectivityThree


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

/-- A constructive statement of the two-direction bound. A third
    fixed point is on one of the two directions or every direction is fixed. -/
def pj_bound (Q : X → X → Prop) :=
  ∀ M N, pj_pair Q M N → ∀ x y, ¬ Origin Q x → ¬ Origin Q y →
    ¬ Aligned Q x y → pj_fixes Q M x → pj_fixes Q M y →
    ∀ z, pj_fixes Q M z →
      Aligned Q x z ∨ Aligned Q y z ∨ ∀ w, pj_fixes Q M w

theorem pj_bound_three (h : pj_bound Q) : pj_three Q := by
  intro M N m x y z nx ny _ xy xz yz fx fy fz
  exact ((h M N m x y nx ny xy fx fy z fz).resolve_left xz).resolve_left yz

theorem pj_decide (p : Spine Q e f o) (nx : ¬ Origin Q x) (z : X) :
    Aligned Q x z ∨ ¬ Aligned Q x z := by
  obtain ⟨w,xw,ker⟩ := pj_annihilator p nx
  obtain ⟨a,ra,zw,_⟩ := pair_value p z w
  rcases p.split ra with zero|na
  · exact .inl (ker z (p.pin zero ▸ zw))
  right
  intro xz
  obtain ⟨_,s⟩ := along_scale p nx xz
  exact na ((pair_unique p zw (scale_pairing_left p s xw (p.times_zero_right s.1))).symm ▸ p.origin)

theorem pj_bound_iff (p : Spine Q e f o) : pj_bound Q ↔ Abelian Q e f := by
  refine ⟨fun h => pj_commutative p (pj_bound_three h),?_⟩
  intro ab M N m x y nx ny xy fx fy z fz
  rcases pj_decide p nx z with xz|xz
  · exact .inl xz
  rcases pj_decide p ny z with yz|yz
  · exact .inr (.inl yz)
  have nz : ¬ Origin Q z := fun h => xz ⟨_,zero_axis h,fun _ => Iff.rfl⟩
  exact .inr (.inr ((pj_three_iff p).mpr ab M N m x y z nx ny nz xy xz yz fx fy fz))

/-- The outputs of each motion at one point are indistinguishable by rows. -/
theorem pj_carry (m : pj_pair Q M N) (mx : M x u) (fix : pj_fixes Q M x) :
    Aligned Q x u := by
  obtain ⟨v,mv,w,r,wv⟩ := fix
  refine ⟨w,r,?_⟩
  intro t
  obtain ⟨y,ny⟩ := m.2.1.2 t
  have test {i} (mi : M x i) : Q x y ↔ Q i t :=
    (identity_probe _ _).symm.trans ((m.2.2 mi ny Eq (identity_dilation Q)).trans (identity_probe _ _))
  exact (wv t).trans ((test mv).symm.trans (test mx))

#print axioms pj_bound
#print axioms pj_bound_three
#print axioms pj_decide
#print axioms pj_bound_iff
#print axioms pj_carry
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
