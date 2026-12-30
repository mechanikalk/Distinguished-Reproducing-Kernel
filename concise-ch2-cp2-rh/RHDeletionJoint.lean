import RHDeletionSkew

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

/-- Keep both individual coefficient pairs before forming their
    product. The exchange condition is exactly centrality for either
    individual action. Pairing them retains one extra alternative. -/
theorem deletion_joint (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (np : ¬ SameRow Q p o) (pn : NormAt Q e o p n)
    (na : ¬ SameRow Q a o) (nc : ¬ SameRow Q c o)
    (rc : Aligned Q e c) (rh : Aligned Q e h)
    (bd : IntrinsicSum Q b d a) (hg : IntrinsicSum Q h g c)
    (ud : am_mul Q e o u d a) (vg : am_mul Q e o v g c)
    (ac : am_mul Q e o a c x) (bh : am_mul Q e o b h y)
    (uv : am_mul Q e o u v n) :
    ∃ z r t, SplitAt Q e o n z u v ∧ am_mul Q e o n y r ∧
      am_mul Q e o z x t ∧ IntrinsicSum Q r t o ∧
      (SymmetricRead Q K L y x ↔ am_star Q e o z z) ∧
      (SymmetricRead Q K L y x ↔ (am_star Q e o u u ∧ am_star Q e o v v) ∨
        hs_central K (DeletionAction Q e o p a b)) ∧
      (hs_central K (DeletionAction Q e o p a b) ↔ am_star Q e o u v) ∧
      (hs_central K (DeletionAction Q e o p a b) ↔ hs_central L (DeletionAction Q e o p c h)) ∧
      ∀ l, IntrinsicSum Q u l v → (hs_central K (DeletionAction Q e o p a b) ↔
        SymmetricRead Q K L y x ∧ ∃ s, am_star Q e o l s ∧ IntrinsicSum Q l s o) := by
  have ra := ad_axis w ac
  have rb := ad_axis w bh
  have rv := ad_axis w vg
  have nx := fun z => ((am_zero w ac).mp z).elim na nc
  have nz := fun z => np ((norm_zero w pn).mp z)
  have nn := ro_self w (ro_diag w (norm_pair_axis w pn))
  obtain ⟨z,_,sp,_⟩ := split_shift w pin rv uv
  obtain ⟨r,t,ny,zx,neg⟩ := paired_coefficient w bd hg ud vg ac bh sp
  have test := coefficient_reality w k' l' nn nz (am_closed w ac rc) nx (am_closed w bh rh) ny zx neg
  have first := deletion_conjugate w k' l' np pn ra na rb bd ud uv
  have other := deletion_conjugate w k' l' np pn rc nc rh hg vg (aq_comm w uv rv)
  have sol := rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,M,D,P,w,k',l'⟩)
  have flip : am_star Q e o u v ↔ am_star Q e o v u :=
    ⟨fun h => am_star_rev w h,fun h => am_star_rev w h⟩
  have both := (first.trans (flip.trans other.symm)).trans (hs_central_both sol _)
  refine ⟨z,r,t,sp,ny,zx,neg,test,?_,first,both,?_⟩
  · apply (test.trans (split_real w pin nn rv sp)).trans
    exact ⟨fun h => h.elim Or.inl (fun p => .inr (first.mpr p)),
      fun h => h.elim Or.inl (fun p => .inr (first.mp p))⟩
  intro l ul
  apply (first.trans (real_and_skew w pin nn rv sp ul)).trans
  exact ⟨fun h => ⟨test.mpr h.1,h.2⟩,fun h => ⟨test.mp h.1,h.2⟩⟩

#print axioms deletion_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
