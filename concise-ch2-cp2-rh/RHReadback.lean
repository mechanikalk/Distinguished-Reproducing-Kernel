import RHDirection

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

variable {K L : X → X → X → Prop} {S : X → Prop} {H : X → X → Prop}

/-- Dividing the adjoint by the positive magnitude gives the same
    scalar as multiplying the reciprocal by that magnitude. -/
theorem normalized_returns (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (pt : am_star Q e o p t) (pr : am_mul Q e o p r e) (pn : NormAt Q e o p n) :
    ∃ a c d, Direction Q e o K L p a c ∧ am_mul Q e o a a n ∧
      am_star Q e o c d ∧ am_mul Q e o c d e ∧ am_mul Q e o a d t ∧ am_mul Q e o a r d ∧
      ∀ b u, Direction Q e o K L p b u → b = a ∧ u = c := by
  have np := fun h => am_one_live w ((am_zero w pr).mpr (.inl h))
  obtain ⟨a,c,dir,aa,⟨d,cd,one⟩,unique⟩ := direction_unique w pin k' l' np pn
  have ac := dir.2.1
  have ca := aq_comm w ac (ad_axis w one)
  have ad := mul_star w ac (ro_self w dir.1.1) cd pt
  obtain ⟨v,ar,_⟩ := am_total w (ad_axis w ac) r
  obtain ⟨_,cv,_⟩ := am_total w (ad_axis w one) v
  have nc := fun h => am_one_live w ((am_zero w one).mpr (.inl h))
  have vd := (am_cancel w nc cv one).mpr (am_rev (am_assoc w ca ar pr cv))
  exact ⟨a,c,d,dir,aa,cd,one,ad,am_move w ar am_refl am_refl vd,unique⟩

/-- Comparison cells determine two different scalar returns. The
    normalized direction and the image-invariant norm are recovered
    alongside them. All assertions refer to the same frame and tables. -/
def ReadingLaws (Q : X → X → Prop) (e o f i : X) (S : X → Prop)
    (K L : X → X → X → Prop) : Prop :=
  (∀ q s, S q → CoverStep Q e S q s → EdgeReturn Q e o f i S K L q s) ∧
  (∀ x y k l, rball Q e o x → rball Q e o y → K x y k → L x y l →
    ∃ a, ap_value Q e o x y a ∧ ∀ u v b, rball Q e o u → rball Q e o v →
      K u v k → L u v l → ap_value Q e o u v b → b = a) ∧
  (∀ q s x y b d k l, S q → S s → am_mul Q e o q x e → am_mul Q e o s y e →
    am_star Q e o s b → am_mul Q e o q b d → K x y k → L x y l →
    ∀ r, (∃ u v a, K u v k ∧ L u v l ∧ ap_value Q e o u v a ∧ am_mul Q e o r a e) ↔ r = d) ∧
  (∀ q s u v p r n m, S q → (¬ SameRow Q q o) → S s → (¬ SameRow Q s o) →
    SameImage Q e S u q → SameImage Q e S v s →
    am_mul Q e o p q s → am_mul Q e o r u v → NormAt Q e o p n → NormAt Q e o r m → n = m) ∧
  (∀ p t r n, am_star Q e o p t → am_mul Q e o p r e → NormAt Q e o p n →
    ∃ a c d, Direction Q e o K L p a c ∧ am_mul Q e o a a n ∧
      am_star Q e o c d ∧ am_mul Q e o c d e ∧ am_mul Q e o a d t ∧ am_mul Q e o a r d ∧
      ∀ b u, Direction Q e o K L p b u → b = a ∧ u = c) ∧
  (∀ p x n t y, OrderAt Q e o i p x n → am_star Q e o p t → am_star Q e o x y →
    OrderAt Q e o i t y n) ∧
  (∀ x n y, Grade Q e o i x n → am_star Q e o x y → Grade Q e o i y n) ∧
  ∃ p n a c, IntrinsicSum Q e i p ∧ IntrinsicSum Q e e n ∧
    CoverStep Q e S e p ∧ PrimeEquation Q e o i p ∧ NormAt Q e o p n ∧
    Direction Q e o K L p a c ∧ am_mul Q e o a a n ∧ am_mul Q e o c c i ∧ ¬ S c

theorem reading_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (h : RootMotion Q e H)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    ReadingLaws Q e o f i (Walk M H o) K L := by
  have eq := (number_layers w pin hi h).2.2.1
  refine ⟨fun _ _ => edge_return w pin hi eq k' l',fun _ _ _ _ => ball_read w pin k' l',
    fun q s _ _ _ _ _ _ sq ss => mixed_read w pin hi k' l' ((eq q).mp sq) ((eq s).mp ss),
    fun q s _ _ _ _ _ _ sq nq ss ns =>
      edge_norm_unique w pin hi eq ((eq q).mp sq) nq ((eq s).mp ss) ns,
    fun _ _ _ _ => normalized_returns w pin k' l',
    fun _ _ _ _ _ => order_star w hi,fun _ _ _ => grade_star w hi,?_⟩
  obtain ⟨p,n,a,c,ei,ee,hp,pn,dir,aa,cc,no⟩ := first_direction w pin hi k' l'
  have step := (cover_iff w pin hi eq (unit_one w hi).1 (am_one_live w)).mpr
    ⟨p,hp,am_one_right w (gaussian_axis w hp.1)⟩
  exact ⟨p,n,a,c,ei,ee,step,hp,pn,dir,aa,cc,fun sc => no ((eq c).mp sc)⟩

#print axioms normalized_returns
#print axioms reading_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
