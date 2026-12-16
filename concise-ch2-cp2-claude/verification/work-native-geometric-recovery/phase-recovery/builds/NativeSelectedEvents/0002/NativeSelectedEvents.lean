import NativeAxisField
import NativeJointSignedHistory

/-! Identify the selected anchor/action pairs with exactly the events of the
native solution. The same event supplies both the return and its anchor. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 1500000
namespace Concise.NativeSelectedEvents
open NativeSelection
open NativeKernelProjection
open NativeCompletedPointGeometry (Point pairing pointNorm phaseCompanion)
open NativeJointSigned (Input direction partner direction_unit partner_orthogonal
  reverse_orthogonal phase_unit action_preserves_pairing frameInput)
open NativeCompletedCompanionScalars (scalarAction)
variable {I : Type} {face : Bool}

theorem input_joint (s : Input face I) : Joint (vector (direction s)) (vector (partner s)) := by
  have hp : pairTrace (vector (direction s)) (vector (partner s))=0 := by
    rw [pairTrace_eq,overlap_pairing,overlap_pairing,point_vector,point_vector,
      partner_orthogonal,reverse_orthogonal _ _ (partner_orthogonal s)]
    grind
  intro sign
  refine ⟨(overlap_pairing _ _).trans (direction_unit s),?_,admits_of_isometry _ _ ?_ sign⟩
  · rw [trace_formula,hp]; grind
  · intro x y
    rw [overlap_pairing,overlap_pairing,point_generator,point_generator,point_vector,point_vector]
    exact action_preserves_pairing _ _ (direction_unit s) (phase_unit s) _ _

theorem input_action (s : Input face I) :
    action (vector (direction s)) (vector (partner s))=NativeJointSigned.action s := by
  funext x
  rw [action,point_generator,point_vector,point_vector,point_vector]
  rfl

theorem joint_input (face : Bool) (I : Type) (u v : Vec 2) (h : Joint u v) :
    ∃ s : Input face I, direction s=point u ∧ NativeJointSigned.action s=action u v := by
  have hu : pointNorm (point u)=1 := (overlap_pairing u u).symm.trans (h face).1
  have hd := recovered_identifies (h face)
  refine ⟨frameInput face (phase u v) hd.1 (point u) hu (fun _ : I => point v),rfl,?_⟩
  funext x
  exact (hd.2 (vector x)).symm

/-- A test on arbitrary functions using only the full native input family,
the action carried by each input and equality of kernel responses. -/
def Visible (I : Type) (face : Bool) (k : Kernels) (F : Point → Point) : Prop :=
  ∀ s : Input face I, (∀ x, F (NativeJointSigned.action s x)=NativeJointSigned.action s (F x)) ∧
    ∀ x y, KernelFoot k (direction s) x y → KernelFoot k (direction s) (F x) (F y)

theorem visible_iff (I : Type) (face : Bool) (k : Kernels) (F : Point → Point) :
    Visible I face k F ↔ Compatible k F := by
  constructor
  · intro h u v hJ
    obtain ⟨s,hu,ha⟩ := joint_input face I u v hJ
    have he := h s
    rw [hu,ha] at he
    exact he
  · intro h s
    have he := h _ _ (input_joint s)
    rw [input_action,point_vector] at he
    exact he

theorem visible_scalar {I : Type} (f : NativeJointSigned.Family I)
    (hf : NativeJointSigned.Specified I f) (face : Bool) (F : Point → Point) :
    Visible I face f.1 F ↔ ∃ a, F=scalarAction a ∧ ∀ b, F=scalarAction b → b=a :=
  (visible_iff I face f.1 F).trans (solution_scalar_iff f hf F)

open NativeCompletedPointGeometry (Scalar star_add star_neg star_mul star_involutive
  star_one firstAxis)
open NativeCauchyScalars (star)

theorem companion_commutes (s : Input face I) (x : Point) :
    phaseCompanion 1 (NativeJointSigned.action s x)=
      NativeJointSigned.action s (phaseCompanion 1 x) := by
  have hs (a b : Scalar) : star (a-b)=star a-star b := by
    change star (a+ -b)=_
    rw [star_add,star_neg]; rfl
  unfold NativeJointSigned.action NativeJointSigned.partner
  rw [act_formula,act_formula]
  apply Prod.ext <;>
    simp only [phaseCompanion,pairing,star_add,star_mul,star_neg,star_one,star_involutive,hs] <;>
    grind only

/-- Commutation even with the entire return family leaves a nonscalar map.
The joint test rejects it. -/
theorem returns_insufficient (I : Type) (face : Bool) :
    ∃ F : Point → Point, (∀ s : Input face I, ∀ x, F (NativeJointSigned.action s x)=
      NativeJointSigned.action s (F x)) ∧ ¬ Visible I face K F := by
  refine ⟨phaseCompanion 1,companion_commutes,fun hv => ?_⟩
  obtain ⟨a,ha,_⟩ := (visible_scalar (NativeJointSigned.selected I)
    (NativeJointSigned.selected_specified I) face _).mp hv
  have hh := congrArg Prod.snd (congrFun ha firstAxis)
  change 1*star 1=a*0 at hh
  rw [star_one] at hh
  exact NativeCauchyScalars.zero_ne_one (by change (0 : Scalar)=1; grind)

end Concise.NativeSelectedEvents
