import RHQuarterAction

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

/-- Recover the positive amplitude from a positive diagonal value. -/
theorem quarter_root (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (pn : ro_positive Q e o n) :
    ∃ d, ro_positive Q e o d ∧ am_star Q e o d d ∧ am_mul Q e o d d n := by
  obtain ⟨⟨t,tt,sq⟩,nn⟩ := pn
  have nt := fun h => nn ((am_zero w sq).mpr (.inl h))
  obtain ⟨d,_,pd,dn,_⟩ := normalize w pin (ad_axis w sq) nt ⟨t,tt,sq⟩
  exact ⟨d,pd,ro_self w pd.1,dn⟩

/-- Positivity for every finite quarter closure. For two coordinates,
    the actual Gram entries, determinant and quadratic form are read
    together. The coefficients and input coordinates are independent
    of the Dirichlet shifts. -/
def QuarterLaws (Q : X → X → Prop) (e o i : X) :=
  (∀ n, ro_positive Q e o n →
    ∃ d, ro_positive Q e o d ∧ am_star Q e o d d ∧ am_mul Q e o d d n) ∧
  (∀ h x y I H, am_star Q e o h h → QuarterPath Q e o x y I H →
    (∃ t, QuarterClosed Q e o i h x y H t) ∧
    ∀ t, QuarterClosed Q e o i h x y H t →
      ro_real_square Q e o t ∧ (t = o ↔ ∀ a, I a → a = o)) ∧
  ∀ d h n m, am_star Q e o d d → am_star Q e o h h →
    am_mul Q e o d d n → am_mul Q e o h h m →
    ∃ j a c b g s r p, QuarterGram Q e o i d h j a c b g ∧
      IntrinsicSum Q n e a ∧ IntrinsicSum Q m e g ∧
      (∃ v, am_mul Q e o i h v ∧ IntrinsicSum Q d v c) ∧
      am_star Q e o c b ∧ am_mul Q e o c b s ∧ IntrinsicSum Q n m s ∧
      am_mul Q e o n m r ∧ IntrinsicSum Q r e p ∧ Area Q e o a c b g p ∧
      ∀ x y, Aligned Q e x → Aligned Q e y →
        (∃ t, QuarterPair Q e o i d h x y t) ∧
        ∀ t, QuarterPair Q e o i d h x y t →
          (ro_real_square Q e o t ∧ (t = o ↔ x = o ∧ y = o)) ∧
          ∃ u v k l z w, MatrixPair Q e o d i e h x y u v ∧
            MatrixPair Q e o d e j h u v k l ∧ MatrixPair Q e o a c b g x y k l ∧
            am_star Q e o x z ∧ am_star Q e o y w ∧ Combination Q e o k l z w t

theorem quarter_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) : QuarterLaws Q e o i := by
  refine ⟨fun _ => quarter_root w pin,?_,?_⟩
  · intro h x y I H hh path
    exact ⟨quarter_closed_total w hi hh path,fun _ => quarter_closed w pin hi hh path⟩
  intro d h n m dd hh dn hm
  obtain ⟨j,a,c,b,g,s,r,p,gram,aa,gg,cc,cb,cs,ns,nr,rp,det⟩ :=
    quarter_gram w hi dd hh dn hm
  refine ⟨j,a,c,b,g,s,r,p,gram,aa,gg,cc,cb,cs,ns,nr,rp,det,?_⟩
  intro x y rx ry
  exact ⟨quarter_pair_total w hi dd hh rx ry,fun _ pair =>
    ⟨quarter_pair w pin hi dd hh pair,quarter_action w dd hh gram rx ry pair⟩⟩

#print axioms quarter_root
#print axioms QuarterLaws
#print axioms quarter_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
