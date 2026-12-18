import RHSpectralRank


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

/-- The operator pairing ⟨Tu,v⟩. In particular u=v gives the
    quadratic form without selecting a named vector Tu. -/
def GramMixed (Q : X → X → Prop) (e o : X) (sign : Bool) {ι : Type}
    (H : (ι → X → Prop) → X → Prop) (Y : ι → X × X) (u v : ι → X) (z : X) :=
  H (fun i a => ∃ r b, GramRead Q e o sign H Y u (Y i) r ∧
    am_star Q e o (v i) b ∧ am_mul Q e o r b a) z

theorem spectral_total (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (ry : ∀ i, I i → Aligned Q e (Y i).1)
    (ru : ∀ i, I i → Aligned Q e (u₁ i)) (rv : ∀ i, I i → Aligned Q e (u₂ i))
    (sign : Bool) : ∃ z, GramMixed Q e o sign H Y u₁ u₂ z := by
  obtain ⟨A,_,read⟩ := spectral_lift w sum ry ru sign
  unfold GramMixed
  refine index_total w sum ?_
  intro i hi
  obtain ⟨t,ti⟩ := spectral_read (B:=Y i) w sum ry ru (ry i hi) sign
  obtain ⟨b,_,vb,_⟩ := am_star_total w (rv i hi)
  obtain ⟨z,tb,_⟩ := am_total w (spectral_axis w (read (Y i) (ry i hi) t ti)) b
  exact ⟨z,t,b,ti,vb,tb⟩

theorem spectral_swap (w : rw_marked Q e o f M D P)
    (entry : GramEntry Q e o sign A B t) (tz : am_star Q e o t z) :
    GramEntry Q e o sign B A z := by
  obtain ⟨x,h,s⟩ := entry
  obtain ⟨y,sy⟩ := hs_sign_total w sign z
  exact ⟨y,hs_swap w h (hs_sign_star w tz (hs_reverse_sign w s) sy),hs_reverse_sign w sy⟩

/-- Both lifts are independent of the second input. They represent
    the full operator pairing, with their order reversed. -/
theorem spectral_mixed (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (ry : ∀ i, I i → Aligned Q e (Y i).1)
    (ra : Aligned Q e A.1) (read : ∀ B : X × X, Aligned Q e B.1 →
      ∀ t, GramRead Q e o sign H Y u₁ B t → GramEntry Q e o sign B A t)
    (rv : ∀ i, I i → Aligned Q e (u₂ i))
    (other : ∀ C : X × X, Aligned Q e C.1 →
      ∀ t, GramRead Q e o sign H Y u₂ C t → GramEntry Q e o sign C B t)
    (mix : GramMixed Q e o sign H Y u₁ u₂ z) : GramEntry Q e o sign B A z := by
  obtain ⟨t,vt⟩ := spectral_read (B:=A) w sum ry rv ra sign
  refine spectral_swap w (other A ra t vt) ?_
  unfold GramRead at vt
  unfold GramMixed at mix
  refine index_sum_star w sum vt mix ?_
  rintro i _ _ hi ⟨_,ai,va⟩ ⟨r,b,ir,vb,rb⟩
  exact ac_star_product w vb (spectral_adjoint w ai (read (Y i) (ry i hi) r ir))
    va (aq_comm w rb (am_star_axis w (am_star_rev w vb)))

theorem spectral_selfadjoint (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (ry : ∀ i, I i → Aligned Q e (Y i).1)
    (ru : ∀ i, I i → Aligned Q e (u₁ i)) (rv : ∀ i, I i → Aligned Q e (u₂ i))
    (uv : GramMixed Q e o sign H Y u₁ u₂ x) (vu : GramMixed Q e o sign H Y u₂ u₁ y) :
    am_star Q e o x y := by
  obtain ⟨_,ra,left⟩ := spectral_lift w sum ry ru sign
  obtain ⟨_,rb,right⟩ := spectral_lift w sum ry rv sign
  exact spectral_adjoint w (spectral_mixed w sum ry ra left rv right uv)
    (spectral_mixed w sum ry rb right ru left vu)

#print axioms GramMixed
#print axioms spectral_total
#print axioms spectral_swap
#print axioms spectral_mixed
#print axioms spectral_selfadjoint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
