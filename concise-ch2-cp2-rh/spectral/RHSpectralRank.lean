import RHSpectralLift


set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C U V W : X × X} {R S T Z : X × X × X}
variable {ι : Type} {I : ι → Prop} {H : (ι → X → Prop) → X → Prop}
variable {Y : ι → X × X} {N : ι → ι → X} {u₁ u₂ u₃ u₄ : ι → X}

/-- Apply the sign once to the coefficients of the common triple. -/
theorem spectral_factor (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e A.1) (sign : Bool) :
    ∃ T, hp_axes Q e T ∧ ∀ B : X × X, ∀ b c, hp_coords Q e o f (B.1,b,c) B.2 →
      ∀ t, GramEntry Q e o sign B A t → hp_dot Q e o T (B.1,b,c) t := by
  obtain ⟨u,v,av⟩ := hp_resolve w ra A.2
  obtain ⟨R,ar,hr⟩ := hp_correct_total w sign av.1
  obtain ⟨k,ek⟩ := hs_sign_total w sign e
  obtain ⟨T,kt⟩ := hp_smul_total w (hs_sign_axis w am_unit ek) R
  refine ⟨T,⟨am_closed w kt.1 hr.1,am_closed w kt.2.1 hr.2.1,
    am_closed w kt.2.2 hr.2.2⟩,?_⟩
  rintro B b c bc t ⟨p,ba,pt⟩
  have d := hp_dot_swap w hr (hp_read_dot w bc av (hp_correct_rev w ar) ba)
  refine hp_dot_scale w d kt ?_
  cases sign
  · exact sign_mul w ek pt
  exact am_move w am_one_left ek am_refl pt

/-- Every image lies in the span of the three fixed coordinate columns.
    The same triple works at every row and for all choices of row names. -/
theorem spectral_rank (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (ry : ∀ i, I i → Aligned Q e (Y i).1) (sign : Bool) :
    ∀ u : ι → X, (∀ i, I i → Aligned Q e (u i)) →
    ∃ T, hp_axes Q e T ∧ ∀ i, I i →
      (∃ t, GramRead Q e o sign H Y u (Y i) t) ∧
      (∃ b c, hp_coords Q e o f ((Y i).1,b,c) (Y i).2) ∧
      ∀ b c, hp_coords Q e o f ((Y i).1,b,c) (Y i).2 →
        ∀ t, GramRead Q e o sign H Y u (Y i) t → hp_dot Q e o T ((Y i).1,b,c) t := by
  intro u ru
  obtain ⟨A,ra,read⟩ := spectral_lift w sum ry ru sign
  obtain ⟨T,rt,dot⟩ := spectral_factor (A:=A) w ra sign
  exact ⟨T,rt,fun i hi => ⟨spectral_read (B:=Y i) w sum ry ru (ry i hi) sign,
    hp_resolve w (ry i hi) (Y i).2,
    fun b c bc t h => dot (Y i) b c bc t (read (Y i) (ry i hi) t h)⟩⟩

theorem spectral_single (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (ry : ∀ i, I i → Aligned Q e (Y i).1)
    (ru : ∀ i, I i → Aligned Q e (u₁ i)) {i : ι} (hi : I i)
    (x₁ : GramRead Q e o sign H Y u₁ (Y i) x) (x₂ : GramRead Q e o sign H Y u₁ (Y i) y) :
    SameRow Q x y := by
  obtain ⟨_,_,read⟩ := spectral_lift w sum ry ru sign
  exact spectral_unique w (read (Y i) (ry i hi) x x₁) (read (Y i) (ry i hi) y x₂)

#print axioms spectral_factor
#print axioms spectral_rank
#print axioms spectral_single
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
