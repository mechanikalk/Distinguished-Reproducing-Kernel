import NativeBlindRecovery

/-! A single readout cannot determine the transverse mark.
Reflecting the second coordinate preserves every signed value
but changes the first image of the turn, for any starting cells. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 2200000
namespace Concise.NativeIncidenceDiagram
open NativeSelection (Vec vec vec_ext anchor transverse overlap_two)
open NativeCompletedScalarAlgebra (Scalar star star_neg star_zero star_one)
open NativeIncidencePlane (ChartMap)
open NativeRelationSelection (orthogonal)

private theorem reversed_volume (sign : Bool) (x y z : Vec 2) :
    SignedVolume orthogonal anchor (transverse 1) sign x y z ↔
      SignedVolume orthogonal anchor (transverse (-1)) sign x y z := by
  let C : ChartMap (@orthogonal 2) := {
    atPoint := id
    onto v := ⟨v 0,v 1,vec_ext _ _ rfl rfl⟩
    inj h := h
    incidence _ _ := Iff.rfl }
  let D : ChartMap (@orthogonal 2) := {
    atPoint := fun v => vec (v 0) (-(v 1))
    onto v := ⟨v 0,-(v 1),vec_ext _ _ rfl (show -(-(v 1))=v 1 by grind only)⟩
    inj := by
      intro u v h
      have h₁ : -(u 1)= -(v 1) := congrFun h 1
      exact vec_ext _ _ (congrFun h 0) (by grind only)
    incidence := by
      intro u v
      unfold orthogonal
      rw [overlap_two,overlap_two]
      change 1+(u 0*star (v 0)+ -(u 1)*star (-(v 1)))=0 ↔ _
      rw [star_neg]
      grind only }
  have axis (a : Scalar) : D.axisPoint a=C.axisPoint a :=
    vec_ext _ _ rfl (show -(0 : Scalar)=0 by grind only)
  have mirror (a b : Scalar) : D.xy a (-b)=C.xy a b :=
    vec_ext _ _ rfl (show -(-b)=b by grind only)
  obtain ⟨a,b,rfl⟩ := C.exists_xy x
  obtain ⟨c,d,rfl⟩ := C.exists_xy y
  have h := signed_iff D sign a (-b) c (-d) z
  rw [mirror,mirror,show D.E=anchor from axis 1,axis,star_neg,
    show (-b)*(-star d)=b*star d by grind only] at h
  exact (signed_iff C sign a b c d z).trans h.symm

theorem single_ambiguity {I : Type} (cells : I → Vec 2 → Vec 2) (sign : Bool) :
    Frame orthogonal anchor (transverse 1) ∧ Frame orthogonal anchor (transverse (-1)) ∧
    transverse 1≠transverse (-1) ∧
    ∃ (k : Vec 2 → Vec 2 → Vec 2) (s t : PointState (Vec 2) I),
      Readout orthogonal anchor (transverse 1) sign k ∧
      Readout orthogonal anchor (transverse (-1)) sign k ∧
      Step orthogonal sign ⟨anchor,transverse 1,cells⟩ k s ∧
      Step orthogonal sign ⟨anchor,transverse (-1),cells⟩ k t ∧
      Turn orthogonal anchor (transverse 1) anchor s.e ∧
      Turn orthogonal anchor (transverse (-1)) anchor t.e ∧ s.e≠t.e := by
  have hf := frame_exists
  have hg : Frame orthogonal anchor (transverse (-1)) := by
    apply (frame_iff _ _).mpr
    refine ⟨((frame_iff _ _).mp hf).1,?_⟩
    rw [overlap_two,overlap_two]
    change 0*star 0+(-1)*star (-1)=(1 : Scalar) ∧ 1*star 0+0*star (-1)=(0 : Scalar)
    rw [star_zero,star_neg,star_one]
    constructor <;> grind only
  have hn : transverse 1≠transverse (-1) := by
    intro he
    have hh : (1 : Scalar)= -1 := congrFun he 1
    exact NativeCauchyScalars.two_ne_zero (by grind only)
  let l := identityRelabel (@orthogonal 2)
  obtain ⟨k,hk⟩ := readout_of_frame l hf sign
  have hj : Readout orthogonal anchor (transverse (-1)) sign k :=
    ⟨fun x y z => (reversed_volume sign x y z).symm.trans (hk.1 x y z),hk.2⟩
  obtain ⟨r,hr⟩ := rotation_of_frame l hf
  obtain ⟨q,hq⟩ := rotation_of_frame l hg
  have hs := generated (s:=⟨anchor,transverse 1,cells⟩) hr hk
  have ht := generated (s:=⟨anchor,transverse (-1),cells⟩) hq hj
  refine ⟨hf,hg,hn,k,_,_,hk,hj,hs,ht,hs.2.2.1,ht.2.2.1,?_⟩
  intro he
  have ho := (reflection_after_turn l hf hs.2.2.1 _).mpr rfl
  rw [he] at ho
  exact hn ((reflection_after_turn l hg ht.2.2.1 _).mp ho)

#print axioms single_ambiguity
end Concise.NativeIncidenceDiagram
