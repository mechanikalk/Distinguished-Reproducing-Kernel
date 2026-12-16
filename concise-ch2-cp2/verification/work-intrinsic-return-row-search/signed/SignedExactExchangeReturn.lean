import SignedExactNull
import SignedExactMultiplication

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

/-- Every middle of a shared-column path ending at a contact
    supports the full recorded answer. The original reference,
    the normalized mark and the common blank remain visible. -/
theorem hs_exact_exchange_fold :
    hs_exact_exchange Q e o ↔
      let step (v x y : X) := ∃ H J, pmv_pair Q H J ∧ H x y ∧ J v e
      let middle (i : X) := ∃ v k, Q k e ∧ step v e i ∧ step v i k
      (∃ i, middle i) ∧ ∀ i, middle i → ∃ f K L,
        pure_record K (pure_record L (
          hs_exact_exchange Q e o ∧ Aligned Q e i ∧ DistinctAxis Q i ∧
          hs_geometry Q i o f K L ∧
          (∀ Z T, pure_chain K L Z T → (VerifiedBit K T ↔ Z) ∧ (VerifiedBit L T ↔ Z)) ∧
          ∃ b c, IntrinsicSum Q i i b ∧ IntrinsicSum Q b i c ∧
            ∀ R, (Equivalent R (Links K) ∨ Equivalent R (Links L)) →
              hs_exact_exchange R i o ∧
              (∀ a, Aligned R i a → a ≠ o → ∃ d, Aligned R i d ∧ d ≠ o ∧
                (∀ t, am_mul R i o a t i ↔ t=d) ∧ (∀ t, am_mul R i o t a i ↔ t=d) ∧
                ∀ x y, am_mul R i o a x y ↔ am_mul R i o d y x) ∧
              (∀ U V, Concise.ContactInput.observe R i U V ↔
                (∀ x y z, U x y z ↔ K x y z) ∧ (∀ x y z, V x y z ↔ L x y z)) ∧
              ∀ u v m n, Concise.ContactInput.observe R i
                (hs_rescale R i o u (rgc_eval R i o m)) (hs_rescale R i o v (rgc_partner R i o n)) ↔
                u=i ∧ v=i ∧ m=c ∧ n=c)) := by
  constructor
  · intro h
    obtain ⟨s,live⟩ := hs_exact_exchange_forward h
    have zero := (hs_exact_scan_parts.mp s).2.1
    obtain ⟨_,some,frame⟩ := (hs_exact_scan_split s).resolve_right
      (fun all => live ((all e).symm ▸ zero))
    refine ⟨some,?_⟩
    intro i mid
    obtain ⟨ei,pin,j,N,D,U,w⟩ := frame i mid
    have mark : rw_at Q i := ⟨o,j,N,_,U,ixc_restore w⟩
    obtain ⟨K,L,sol⟩ := un_support.mp mark
    obtain ⟨p,f,g⟩ := hs_report sol
    obtain ⟨_,_,_,r⟩ := g.2.2.1
    have eq := pin (rw_exact pin (total_aligned_flip (hs_col_blank zero i)))
      (hs_shift_blank r.1.2.1 zero)
    subst p
    obtain ⟨b,c,ii,bi,read⟩ := hs_exact_scan_faces sol pin zero
    refine ⟨f,K,L,(au_both (rax_solution_iff.mp sol)).mpr
      ⟨h,ei,pin,g,hs_exact_readback sol,b,c,ii,bi,?_⟩⟩
    intro R side
    obtain ⟨sr,_,obs,scales⟩ := read R side
    obtain ⟨_,_,_,_,_,m⟩ := (rax_recover.mp (hs_exact_decode sol pin R side).1).1
    have ret := hs_exact_exchange_iff.mpr ⟨sr,pmx_live m.1 (ra_step m)⟩
    exact ⟨ret,hs_exact_exchange_inverse ret,obs,scales⟩
  rintro ⟨⟨i,path⟩,all⟩
  obtain ⟨_,_,_,record⟩ := all i path
  exact (pure_record_read (pure_record_read record)).1

/-- A closed instance includes the original test, the two returned
    tests and every geometric clause, with the same two tables. -/
theorem hs_exact_exchange_model :
    ∃ (Y : Type) (Q : Y → Y → Prop) (e o i f : Y) (K L : Y → Y → Y → Prop),
      pure_record K (pure_record L (
        hs_exact_exchange Q e o ∧ Aligned Q e i ∧ DistinctAxis Q i ∧ hs_geometry Q i o f K L ∧
        hs_exact_exchange (Links K) i o ∧ hs_exact_exchange (Links L) i o ∧
        ∀ Z T, pure_chain K L Z T → (VerifiedBit K T ↔ Z) ∧ (VerifiedBit L T ↔ Z))) := by
  obtain ⟨Y,Q,h⟩ := sgl_exists
  obtain ⟨e,o,move⟩ := hs_exact_exchange_datum.mp h
  obtain ⟨⟨i,path⟩,all⟩ := hs_exact_exchange_fold.mp move
  obtain ⟨f,K,L,record⟩ := all i path
  obtain ⟨_,ei,pin,geo,back,_,_,_,_,read⟩ := pure_record_read (pure_record_read record)
  exact ⟨Y,Q,e,o,i,f,K,L,(au_both (rax_solution_iff.mp geo.2.1)).mpr
    ⟨move,ei,pin,geo,(read (Links K) (.inl (fun _ _ => Iff.rfl))).1,
     (read (Links L) (.inr (fun _ _ => Iff.rfl))).1,back⟩⟩

#print axioms hs_exact_exchange_fold
#print axioms hs_exact_exchange_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
