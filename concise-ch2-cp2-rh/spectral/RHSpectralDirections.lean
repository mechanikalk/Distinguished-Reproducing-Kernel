import RHSpectralEigen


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

/-- The compact quadratic form is nonnegative on the whole
    coefficient space, including vectors in its kernel. -/
theorem spectral_psd (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (ry : ∀ i, I i → Aligned Q e (Y i).1)
    (ru : ∀ i, I i → Aligned Q e (u₁ i)) (p : GramMixed Q e o true H Y u₁ u₁ x) :
    ro_real_square Q e o x := by
  obtain ⟨_,ra,lift⟩ := spectral_lift w sum ry ru true
  exact spectral_compact w (spectral_mixed w sum ry ra lift ru lift p)

theorem spectral_nonnegative (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (ry : ∀ i, I i → Aligned Q e (Y i).1)
    (eig : GramEigen Q e o true I H Y c u₁) :
    ro_real_square Q e o c := by
  obtain ⟨_,_,_,_,pos,m,mix⟩ := spectral_eigen w sum ry eig
  exact ro_quot w pos.1 (spectral_psd w sum ry eig.1 mix) pos.2 m

theorem spectral_opposed (w : rw_marked Q e o f M D P)
    (cp : IntrinsicSum Q c p o) (pp : ro_positive Q e o p)
    (pd : ro_positive Q e o d) (cd : am_mul Q e o c d t) :
    ∃ z, ro_positive Q e o z ∧ IntrinsicSum Q t z o := by
  have rd := am_star_axis w (ro_self w pd.1)
  obtain ⟨z,dz,_⟩ := am_total w rd p
  exact ⟨z,spectral_strict w pd pp dz,ag_distrib w cp (aq_comm w cd rd) dz (am_zero_right w rd)⟩

theorem spectral_vanish (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (eig : GramEigen Q e o sign I H Y c u₁) (orth : IndexPair Q e o H u₁ u₂ o) :
    GramMixed Q e o sign H Y u₁ u₂ o :=
  by
    obtain ⟨_,_,_,_,rc⟩ := spectral_norm w sum eig
    exact spectral_eigen_scale w sum eig orth (am_zero_right w rc)

/-- The order reversal of the lifted form leaves orthogonality intact. -/
theorem spectral_miss (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (ry : ∀ i, I i → Aligned Q e (Y i).1)
    (ra : Aligned Q e A.1) (read : ∀ B : X × X, Aligned Q e B.1 →
      ∀ t, GramRead Q e o sign H Y u₁ B t → GramEntry Q e o sign B A t)
    (rv : ∀ i, I i → Aligned Q e (u₂ i))
    (other : ∀ C : X × X, Aligned Q e C.1 →
      ∀ t, GramRead Q e o sign H Y u₂ C t → GramEntry Q e o sign C B t)
    (miss : GramMixed Q e o sign H Y u₁ u₂ o) : hs_form Q e o sign A B o :=
  hs_swap w (spectral_zero w (spectral_mixed w sum ry ra read rv other miss) am_refl)
    am_star_zero

#print axioms spectral_psd
#print axioms spectral_nonnegative
#print axioms spectral_opposed
#print axioms spectral_vanish
#print axioms spectral_miss
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
