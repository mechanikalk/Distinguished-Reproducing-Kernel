import StreamReturn

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.SectionLimit
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F] {p q u v l m t w k : F} {a b c d x y z : F}

open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

open Probes (Entries)
open SectionBalance
variable {r s f g j l₁ l₂ : Nat → F}

open CycleForms PhaseGrowth

/-- Visibility is the existing temperature test. Its scale can be
    arbitrary. An observed axis value has a uniform squared norm bound. -/
theorem visible_cap (m : Pt F) (z : F)
    (seen : History.Visible (Entries (compactPoint (F:=F))) pe pf m (z,𝟘)) :
    Cone ((𝟙 + m.1*m.1†) + -(z*z†)) := by
  obtain ⟨law,eq⟩ := ReflectionExamples.model_frame F
  have d := model_tests F
  let c := 𝟙 + z*z†
  have key : Entries (compactPoint (F:=F)) (z,𝟘) (z,𝟘) (cu c,𝟘) := by
    change compactPoint (z,𝟘) (z,𝟘) = (cu c,𝟘)
    unfold compactPoint h c
    dsimp only
    rw [zero_mul,add0]
    rfl
  obtain ⟨_,⟨v,u,adj,prod⟩,sum⟩ := (History.visible_iff law key).mp seen
  have va := (gap_adjoint d eq _ _).mpr adj
  obtain ⟨b,rfl⟩ := (model_axis_iff v).mp va.radial
  obtain rfl := (model_adjoint_iff b u).mp va
  obtain rfl := (model_times_iff b b† _).mp ((gap_times d eq _ _ _).mpr prod)
  have add := (model_plus_iff (cu c) (b*b†) _).mp ((gap_plus d eq _ _ _).mpr sum)
  have e : m.1 = cu c + b*b† := congrArg Prod.fst add
  have hz : Cone (z*z†) := ⟨z,rfl⟩
  have hc : Cone c := cone_join cone_one hz
  have lo : Cone (m.1 + -(z*z†)) := by
    rw [e,show cu c + b*b† + -(z*z†) = (𝟙 + z*z†*(c+𝟙)*c) + b*b† by unfold c cu; fring]
    exact cone_join (cone_join cone_one (cone_prod (cone_prod hz (cone_join hc cone_one)) hc)) ⟨_,rfl⟩
  have hm := cone_up lo hz
  apply cone_chain _ lo
  rw [cone_fixed hm,show 𝟙+m.1*m.1 + -m.1 = (𝟙 + -m.1)*(𝟙 + -m.1) + m.1 by fring]
  exact cone_join (cone_sq (by rw [cjA,cj1,cjN,cone_fixed hm])) hm

theorem exact_pole (sk : a† = -a) (sq : a*a = -𝟙) :
    negPoint (sm a pe) (sm a pe) = po := by
  unfold negPoint
  rw [(pole_iff_square sk).mpr sq,chartInv_zero]
  rfl

/-- At any fixed resolution, even after retuning the temperature, the
    negative diagonal remains visible late exactly at coincidences of
    the two transports, provided the scale can resolve the origin. -/
theorem thermal_pole (join : JointTail f g) (sk : ∀ n, (f n)† = -(f n))
    (prod : ∀ n, f n*g n = -𝟙) (m : Pt F) :
    let K := Entries (compactPoint (F:=F))
    ∃ r : Nat, ∀ i, r ≤ i →
      (History.Visible K pe pf m (negPoint (sm (f i) pe) (sm (f i) pe)) ↔
       f i=g i ∧ History.Visible K pe pf m po) := by
  intro K
  obtain ⟨r,test⟩ := pole_selects join sk prod (cone_join cone_one
    (show Cone (m.1*m.1†) from ⟨_,rfl⟩))
  refine ⟨r,?_⟩
  intro i hi
  have pin (e : f i=g i) := exact_pole (sk i) ((paired_equal (prod i)).mpr e)
  constructor
  · intro seen
    have e := (test i hi).mp (visible_cap m _ seen)
    exact ⟨e,pin e ▸ seen⟩
  rintro ⟨e,seen⟩
  rw [pin e]
  exact seen

#print axioms visible_cap
#print axioms exact_pole
#print axioms thermal_pole
end Concise.FieldModel.SectionLimit
