import SignedExactGeometry

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

variable {sign : Bool}

/-- A later record on either face is verified precisely when the
    original proposition holds, including when it was an implication. -/
theorem hs_exact_readback (s : rax_solution Q e K L) (Z T : Prop) (c : pure_chain K L Z T) :
    (VerifiedBit K T ↔ Z) ∧ (VerifiedBit L T ↔ Z) := by
  have back := au_chain_iff (rax_solution_iff.mp s) c
  have v := hs_exact_verified s T
  exact ⟨v.1.trans back,v.2.trans back⟩

/-- One realization, with the quantifiers over records and candidate
    tables inside the choice of a single pair. The recorded proposition
    includes the rule for reading back any chain of records. -/
theorem hs_exact_common_model :
    ∃ (Y : Type) (Q : Y → Y → Prop) (e o b c f : Y) (K L : Y → Y → Y → Prop),
      let recovered : Prop :=
        Concise.ContactInput.datum Q ∧ rax_solution Q e K L ∧ DistinctAxis Q e ∧
        Origin Q o ∧ IntrinsicSum Q e e b ∧ IntrinsicSum Q b e c ∧
        (∀ x y z, K x y z ↔ ac_compact Q e o x y z) ∧
        (∀ x y z, L x y z ↔ ac_partner Q e o x y z) ∧
        (∀ x y, ∃ q t, hs_read Q e o true e x e y q t) ∧
        (∃ x, x ≠ o ∧ rball Q e o x ∧ ∃ q t, hs_read Q e o false e o e x q t) ∧
        (¬ ∃ q t, hp_line Q e o false e e o f e e o f q t) ∧
        (∃ q t, hp_line Q e o true e e o f e e o f q t) ∧
        (∀ x y, Aligned Q e x → Aligned Q e y →
          (∃ a, Aligned Q e a ∧ ∀ z, IntrinsicSum Q x y z ↔ z = a) ∧
          (∃ b, Aligned Q e b ∧ ∀ z, IntrinsicSum Q y z x ↔ z = b) ∧
          (∃ c, Aligned Q e c ∧ ∀ z, am_mul Q e o x y z ↔ z = c) ∧
          (∃ d, Aligned Q e d ∧ am_star Q e o d x ∧ ∀ z, am_star Q e o x z ↔ z = d) ∧
          ∀ n, rc_count Q e o n → ∃ t, Aligned Q e t ∧ ∀ z, rpow_at Q e o x n z ↔ z = t) ∧
        (∀ F, (F = K ∨ F = L) → ∀ (Z W : Prop) (x y : Y),
          ReadsBit F Z x → ReadsBit F W y → ∀ z,
            (IntrinsicSum Q x z e ↔ ReadsBit F (¬ Z) z) ∧
            (am_mul Q e o x y z ↔ ReadsBit F (Z ∧ W) z) ∧
            ((∃ a b, IntrinsicSum Q x a e ∧ am_mul Q e o a y b ∧ IntrinsicSum Q x b z) ↔
              ReadsBit F (Z ∨ W) z)) ∧
        (∀ Z T, pure_chain K L Z T → (VerifiedBit K T ↔ Z) ∧ (VerifiedBit L T ↔ Z)) ∧
        ∀ R, (Equivalent R (Links K) ∨ Equivalent R (Links L)) →
          Concise.ContactInput.datum R ∧ rax_solution R e K L ∧ Origin R o ∧
          (∀ U V, Concise.ContactInput.observe R e U V ↔
            (∀ x y z, U x y z ↔ K x y z) ∧ (∀ x y z, V x y z ↔ L x y z)) ∧
          (∀ u v i j, Concise.ContactInput.observe R e
            (hs_rescale R e o u (rgc_eval R e o i)) (hs_rescale R e o v (rgc_partner R e o j)) ↔
            u = e ∧ v = e ∧ i = c ∧ j = c) ∧
          (∀ x y z, IntrinsicSum Q x y z ↔ IntrinsicSum R x y z) ∧
          (∀ x y z, am_mul Q e o x y z ↔ am_mul R e o x y z) ∧
          (∀ a, (Aligned R e a ∧ a ≠ o) ↔
            ∃ d, Aligned R e d ∧ d ≠ o ∧
              (∀ t, am_mul R e o a t e ↔ t = d) ∧ (∀ t, am_mul R e o t a e ↔ t = d)) ∧
          (∀ sign a x b y q t, hs_read Q e o sign a x b y q t ↔ hs_read R e o sign a x b y q t) ∧
          ∀ sign a x b y c u d v q t,
            hp_line Q e o sign a x b y c u d v q t ↔ hp_line R e o sign a x b y c u d v q t
      recovered ∧ ∀ T, pure_chain K L recovered T → VerifiedBit K T ∧ VerifiedBit L T := by
  obtain ⟨Y,Q,h⟩ := sgl_exists
  obtain ⟨e,o,f,K,L,s,pin,z,k,l,_,all,ball,_,miss,hit,ho,⟨x,hx,nx⟩,_,_,_,_,metric⟩ :=
    hs_exact_geometry h
  obtain ⟨p,d,M,D,P,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  have op := pin (rw_exact pin (am_null w)) ((am_is_zero w).mp z)
  subst p
  obtain ⟨b,ee⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨c,be⟩ := (an_group w).reversible.toProbeSum.total b e
  have record (Z : Prop) (proof : Z) :
      Z ∧ ∀ T, pure_chain K L Z T → VerifiedBit K T ∧ VerifiedBit L T :=
    ⟨proof,hs_exact_register Z proof Y Q e K L s⟩
  refine ⟨Y,Q,e,o,b,c,f,K,L,record _ ?_⟩
  refine ⟨h,s,pin,z,ee,be,k,l,all,⟨x,nx,hx,ball o x ho hx⟩,miss,hit,
    fun _ _ => hs_exact_scalar_graphs w pin,?_,hs_exact_readback s,?_⟩
  · intro F face
    obtain ⟨zero,one⟩ := hs_exact_bit_names w pin s k l face
    exact (hs_exact_bit_operations w pin zero one).2
  intro R side
  obtain ⟨sr,pr,hr⟩ := hs_exact_decode s pin R side
  obtain ⟨⟨_,r⟩,add,mul⟩ := hs_exact_frame_return w k l side
  obtain ⟨_,origin,_,point,line⟩ := metric R e sr
  exact ⟨hr,sr,origin,hs_exact_repeat s R side,
    hs_exact_four_parameters r pr ((add e e b).mp ee) ((add b e c).mp be),
    add,mul,hs_exact_axis_inverse r pr,point,line⟩

#print axioms hs_exact_readback
#print axioms hs_exact_common_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
