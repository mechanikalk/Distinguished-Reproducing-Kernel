import RHGramSpecialization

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
variable {sign : Bool}


/-- The packet links the measured signed forms to the characteristic
    polynomial and to the independently constructed phase witnesses.
    Positive diagonals are requested only for square-root amplitudes. -/
def GramLaws (Q : X → X → Prop) (e o f : X) (K L : X → X → X → Prop) :=
  CycleLaws Q e o f K L ∧
  (∀ sign (A B C : X × X) U V W i j r d,
    hp_gram_column Q e o sign A.1 A.2 B.1 B.2 C.1 C.2 A.1 A.2 U →
    hp_gram_column Q e o sign A.1 A.2 B.1 B.2 C.1 C.2 B.1 B.2 V →
    hp_gram_column Q e o sign A.1 A.2 B.1 B.2 C.1 C.2 C.1 C.2 W →
    am_mul Q e o U.1 V.2.1 i → am_mul Q e o i W.2.2 j → hp_det Q e o U V W r →
      (GramNormalized Q e o sign A B C d ↔ ¬ SameRow Q j o ∧ am_mul Q e o j d r)) ∧
  (∀ sign (A B C : X × X), Aligned Q e A.1 → Aligned Q e B.1 → Aligned Q e C.1 →
    ¬ hs_form Q e o sign A A o → ¬ hs_form Q e o sign B B o → ¬ hs_form Q e o sign C C o →
      ∃ a b c r d, GramTriangle Q e o sign A B C a b c r d) ∧
  (∀ sign A B C r, CycleTriangle Q e o sign A B C r ↔
    GramLoop Q e o sign A B C r ∧ ¬ SameRow Q r o) ∧
  (∀ sign A B C a b c r d, GramTriangle Q e o sign A B C a b c r d →
    (∃ s g h k p, am_star Q e o r s ∧ IntrinsicSum Q a b g ∧ IntrinsicSum Q c g h ∧
      IntrinsicSum Q r s k ∧ IntrinsicSum Q e k p ∧ IntrinsicSum Q h d p) ∧
    (∀ n k, IntrinsicSum Q e n o → (GramCharacteristic Q e o sign A B C n k ↔ IntrinsicSum Q d k o)) ∧
    (∀ s l, am_star Q e o r s → Aligned Q e l →
      ∃ h, IntrinsicSum Q e h l ∧ (∃ k, GramCharacteristic Q e o sign A B C h k) ∧
      ∀ k, GramCharacteristic Q e o sign A B C h k ↔ RankCubic Q e o a b c r s h k) ∧
    (∀ U V W i j k, hs_smul Q e o i A U → hs_smul Q e o j B V → hs_smul Q e o k C W →
      ¬ SameRow Q i o → ¬ SameRow Q j o → ¬ SameRow Q k o →
      GramTriangle Q e o sign U V W a b c r d ∧
      ∀ h l, Aligned Q e h → (GramCharacteristic Q e o sign A B C h l ↔ GramCharacteristic Q e o sign U V W h l)) ∧
    ((∃ d, hs_form Q e o sign A A d ∧ ro_positive Q e o d) →
     (∃ d, hs_form Q e o sign B B d ∧ ro_positive Q e o d) →
     (∃ d, hs_form Q e o sign C C d ∧ ro_positive Q e o d) →
     ∃ x u y z v t i s,
      Amplitude Q e o (hs_form Q e o sign) A B x ∧
      Amplitude Q e o (hs_form Q e o sign) A C u ∧
      Amplitude Q e o (hs_form Q e o sign) B A y ∧
      Amplitude Q e o (hs_form Q e o sign) B C z ∧
      Amplitude Q e o (hs_form Q e o sign) C A v ∧
      Amplitude Q e o (hs_form Q e o sign) C B t ∧
      am_star Q e o x y ∧ am_star Q e o z t ∧ am_star Q e o v u ∧
      am_mul Q e o x y a ∧ am_mul Q e o z t b ∧ am_mul Q e o v u c ∧
      am_mul Q e o x z i ∧ am_mul Q e o i v r ∧ am_star Q e o r s ∧
      hp_det Q e o (e,x,u) (y,e,z) (v,t,e) d ∧
      ∀ h k, Aligned Q e h → (CenteredDet Q e o x u y z v t h k ↔ RankCubic Q e o a b c r s h k))) ∧
  (∀ sign sign' A B C U V W a b c r d a' b' c' r' d' s s' k k',
    GramTriangle Q e o sign A B C a b c r d → GramTriangle Q e o sign' U V W a' b' c' r' d' →
    SameRow Q a a' → SameRow Q b b' → SameRow Q c c' →
    am_star Q e o r s → am_star Q e o r' s' → IntrinsicSum Q r s k → IntrinsicSum Q r' s' k' →
      (SameRow Q d d' ↔ SameRow Q k k')) ∧
  (∃ x y z a b c r s d t i j,
      GramTriangle Q e o true (e,o) (e,x) (e,y) a b c r d ∧
      GramTriangle Q e o true (e,o) (e,x) (e,z) a b c s t ∧
      am_star Q e o r r ∧ am_star Q e o s s ∧ IntrinsicSum Q r s o ∧
      IntrinsicSum Q r r i ∧ IntrinsicSum Q s s j ∧
      ¬ SameRow Q i j ∧ ¬ SameRow Q d t) ∧
  (∃ x y z a b c r s d t,
      GramTriangle Q e o true (e,o) (e,x) (e,y) a b c r d ∧
      GramTriangle Q e o true (e,o) (e,x) (e,z) a b c s t ∧ ¬ SameRow Q d t ∧
      ∀ h, Aligned Q e h → ∃ i j, GramCharacteristic Q e o true (e,o) (e,x) (e,y) h i ∧
        GramCharacteristic Q e o true (e,o) (e,x) (e,z) h j ∧ ¬ SameRow Q i j) ∧
  ∃ x y z a b c r s d t,
      GramTriangle Q e o true (e,o) (e,x) (e,y) a b c r d ∧
      GramTriangle Q e o true (e,o) (e,x) (e,z) a b c s t ∧ ¬ SameRow Q d t ∧
      ∀ h i j, GramCharacteristic Q e o true (e,o) (e,x) (e,y) h i →
        GramCharacteristic Q e o true (e,o) (e,x) (e,z) h j → ¬ SameRow Q i j

theorem gram_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) : GramLaws Q e o f K L := by
  refine ⟨cycle_laws w pin k' l',?_,?_,fun _ _ _ _ _ => gram_loop_cycle w,?_,?_,
    phase_example w pin,phase_cubic w pin,phase_disjoint w pin⟩
  · intro sign A B C U V W i j r d
    exact gram_normalized_at (A:=A) (B:=B) (C:=C) w
  · intro sign A B C
    exact gram_triangle_total w sign
  · intro sign A B C a b c r d tri
    refine ⟨gram_triangle_identity w tri,fun _ _ => gram_constant w pin tri.2.2.2.2,
      fun _ _ => gram_packet_cubic w tri,?_,gram_specialization w pin tri⟩
    intro U V W i j k ia jb kc ni nj nk
    exact ⟨(gram_triangle_gauge w pin ia jb kc ni nj nk).mp tri,
      fun _ _ => gram_cubic_gauge w pin tri ia jb kc ni nj nk⟩
  intro sign sign' A B C U V W a b c r d a' b' c' r' d' s s' k k'
  exact gram_triangle_compare w

theorem gram_from_datum (h : Concise.ContactInput.datum Q) :
    ∃ e o f K L, Origin Q o ∧ hs_shared Q e K L ∧ GramLaws Q e o f K L ∧
      hs_member K L (GramLaws Q e o f K L) := by
  obtain ⟨e,K,L,sol,pin⟩ := hs_exact_criterion.mp h
  obtain ⟨o,f,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have law := gram_laws w pin k' l'
  exact ⟨e,o,f,K,L,ra_origin w,hs_at_pair sol pin,law,(hs_member_rule sol _).mp law⟩

theorem gram_model :
    ∃ X : Type, ∃ Q : X → X → Prop, Concise.ContactInput.datum Q ∧
    ∃ e o f K L, Origin Q o ∧ hs_shared Q e K L ∧ GramLaws Q e o f K L ∧
      hs_member K L (GramLaws Q e o f K L) := by
  obtain ⟨X,Q,_,_,_,h,_⟩ := hs_response_exists
  exact ⟨X,Q,h,gram_from_datum h⟩

#print axioms GramLaws
#print axioms gram_laws
#print axioms gram_from_datum
#print axioms gram_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
