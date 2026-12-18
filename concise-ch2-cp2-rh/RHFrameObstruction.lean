import RHFrameGrowth
import RHFrameDirection

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}


open Concise.TransverseLab (Skew minus_live)
open Concise.TransverseLab.Three (single_complex growth_complex frame_read_total frame_read_shift
  frame_read_fibre frame_read_flip row_eq third silent h_zero po)
open Concise.ThreeField (three_skew)

/-- Exact return is checked for the entire table, including all
    paired motions. Even the designated turn moves the unit.
    Only the second-axis visibility test is deleted from the step. -/
theorem frame_missing_access :
    ∃ (X : Type) (Q : X → X → Prop) (e o f : X) (M D : X → X → Prop)
      (K : X → X → X → Prop),
      (∀ x y, Q x y → Q y x) ∧ pmx_map Q M ∧ M o e ∧ sgl_axis Q e o ∧
      sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧ D e f ∧ e≠f ∧ sgl_row Q e D ∧
      (∀ x, M x o → ent_same Q e e x x) ∧
      (∀ x u, M x u → (∃ t, Radial Q e t ∧ Q u t) ∨ Q x e ∧
        ((Radial Q e x ∧ ent_same Q e e x x) ∨
          ∃ a V, Bridge Q Q V ∧ V x a ∧ Radial Q e a)) ∧
      (∀ x y, SameRow Q x y → x=y) ∧
      (∀ x y, ∃ t, ent_kernel Q e x y t ∧ ∀ z, ent_kernel Q e x y z → z=t) ∧
      (∃ k, Radial Q e k ∧ ∀ x y, Q x y ↔ ent_kernel Q e x y k) ∧
      FrameUnit Q e ∧
      (∀ x y z, K x y z ↔ ∃ t, ent_kernel Q e x y t ∧ M t z) ∧
      (∀ x y, ∃ z, K x y z ∧ ∀ t, K x y t → t=z) ∧
      (∀ x z, ConstantRow K x z ↔ x=o ∧ z=e) ∧
      (∀ x y, Q x y ↔ K x y o) ∧ Equivalent Q (Links K) ∧ KeepsLabels K D ∧
      (∀ A B, pmv_pair Q A B → ∀ x y u v, A x u → B y v → ∀ z, K x y z ↔ K u v z) ∧
      FrameGrowth Q K o M ∧ ¬ sgl_step Q e f M ∧
      Origin Q o ∧ (∀ i j, ¬ Origin Q i → ¬ Origin Q j →
        ∃ x y u w, M x u ∧ M y o ∧ Contact.Agree Q i u o ∧ Contact.Agree Q j u o ∧
          Q u w ∧ ¬ Contact.Row Q u o ∧ ¬ Contact.Row Q x y) ∧
      (∀ a, ¬ FrameAccess Q a) ∧ (∀ x y z, ¬ hs_rebuild K x y z) ∧
      ¬ Concise.ContactInput.datum Q := by
  obtain ⟨sym,pm,oe,axis,quiet,d,fe,row,diag,step,all,off,bad,no⟩ := single_complex
  obtain ⟨ne,ef,_⟩ := frame_read_flip three_skew
  obtain ⟨K,read,total,pin,fibre,links,keep,eq⟩ := frame_read_shift three_skew
  have sep := @row_eq _ three_skew
  have absent := fun a acc => (frame_access_iff.mp acc).elim
    (fun o h => h.elim (fun M fr => bad a o M fr))
  refine ⟨_,_,_,_,_,_,_,K,sym,pm,oe,axis,quiet,d,fe,ef,ne,row,diag,step,fun _ _ h => sep h,
    frame_read_total three_skew,frame_read_fibre three_skew,?_,read,total,pin,fibre,links,keep,
    fun A B p x y u v xu yv => eq x y u v (all A B p x y u v xu yv),
    frame_restrict total growth_complex,off,?_,?_,absent,?_,fun h => no (sgl_literal.mp h)⟩
  · intro A p x y u v xu yv t
    have same := all A A p x y u v xu yv
    exact ⟨fun r => ⟨r.1,fun _ _ i => (same _ _ i).symm.trans (r.2 _ _ i)⟩,
      fun r => ⟨r.1,fun _ _ i => (same _ _ i).trans (r.2 _ _ i)⟩⟩
  · exact fun t h => @minus_live _ three_skew (h.symm.trans (@h_zero _ three_skew t))
  · intro i j ni nj
    have zero : Origin (@Concise.TransverseLab.Three.Q _ three_skew) (@po _ three_skew) :=
      fun t h => @minus_live _ three_skew (h.symm.trans (@h_zero _ three_skew t))
    obtain ⟨u,hu,hv,w,uw⟩ := @third _ three_skew i j
    have qi := @silent _ three_skew u i (fun eq => ni (eq.symm ▸ zero)) hu
    have qj := @silent _ three_skew u j (fun eq => nj (eq.symm ▸ zero)) hv
    obtain ⟨x,xu⟩ := pm.2.1 u
    obtain ⟨y,yo⟩ := pm.2.1 (@po _ three_skew)
    exact ⟨x,y,u,w,xu,yo,
      (frame_directional sym).mpr (fun t rt => ⟨fun h => (qi t rt h).elim,fun h => (zero t h).elim⟩),
      (frame_directional sym).mpr (fun t rt => ⟨fun h => (qj t rt h).elim,fun h => (zero t h).elim⟩),
      uw,fun r => zero w ((r w).mp uw),fun same => zero w ((pmx_row sym pm xu yo same w).mp uw)⟩
  intro x y z hit
  have unit := (pin _ _).mpr ⟨rfl,rfl⟩
  exact absent _ (frame_rebuild_open links ⟨_,unit⟩ (fun {_ _} _ r => sep r) hit).1

#print axioms frame_missing_access
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
