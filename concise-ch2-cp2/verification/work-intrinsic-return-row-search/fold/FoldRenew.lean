import FoldLevels
import SignedUnitGrowth
import ScriptSignImages

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same)
open Release RayCycle RowsTurn Temperature Ordered PolarCode Positive ScriptSign

variable {X : Type} {Q : X → X → Prop} {e o f : X} {K L : X → X → X → Prop}

variable {M D P : X → X → Prop} {x y u v a : X} {S : X → Prop}

/-- Equal values on a single reference column give identical readings
    in both orders on every scalar column. This argument works directly
    on the local contact structure, even without a second direction. -/
theorem hs_repeat_axis (s : hs_exact_local Q e o)
    (p : ap_value Q e o x e a) (q : ap_value Q e o y e a) (et : Aligned Q e u) :
    (Q x u ↔ Q y u) ∧ ∀ z, (ap_value Q e o x u z ↔ ap_value Q e o y u z) ∧
      (ap_value Q e o u x z ↔ ap_value Q e o u y z) := by
  obtain ⟨_,_,access,_,_⟩ := hs_exact_local_base s
  have compare {t : X} (axis : Aligned Q e t) : Q x t ↔ Q y t := by
    have m : am_mul Q e o t e t := by
      rcases access axis with row|⟨_,_,h,ht⟩
      · exact .inl ⟨am_rev row,am_rev row⟩
      exact .inr ⟨_,_,h,ht,ht⟩
    exact (p.2 m).trans (q.2 m).symm
  have agree {t b : X} (m : am_mul Q e o t u b) : Q x b ↔ Q y b := by
    apply compare
    rcases m with ⟨_,bo⟩|⟨_,_,h,_,ub⟩
    · exact am_along (hs_axis_zero s.2.1 e) (am_rev bo)
    exact (h.1.2.2 ub e).mp et
  refine ⟨compare et,?_⟩
  intro z
  have left (b : X) : ap_value Q e o x u b ↔ ap_value Q e o y u b :=
    ⟨fun r => ⟨r.1,fun m => (agree m).symm.trans (r.2 m)⟩,
     fun r => ⟨r.1,fun m => (agree m).trans (r.2 m)⟩⟩
  have rev {v w : X} (p : ap_value Q e o v w z) :
      ∃ b, am_star Q e o b z ∧ ap_value Q e o w v b := by
    obtain ⟨b,_,read⟩ := hs_local_adjoint s p.1
    exact ⟨b,(read b).2.1.mpr rfl,(hs_local_hermitian s p).mpr ((read b).1.mpr rfl)⟩
  refine ⟨left z,?_,?_⟩
  · intro h
    obtain ⟨b,st,r⟩ := rev h
    exact (hs_local_hermitian s ((left b).mp r)).mpr st
  intro h
  obtain ⟨b,st,r⟩ := rev h
  exact (hs_local_hermitian s ((left b).mpr r)).mpr st

/-- A finite list of old second coordinates cannot contain all answers
    to its compact unit column. Use a fresh answer as the new second
    coordinate and copy the first coordinate exactly. One probe then
    distinguishes the new row from every old row simultaneously. -/
theorem hs_repeat_fresh (w : rw_marked Q e o f M D P)
    (pin : DistinctAxis Q e) (k : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (fin : Batch S) (x : X) :
    ∃ a t b y u, ap_value Q e o x e a ∧ ap_value Q e o y e a ∧
      ((∃ z, S z ∧ ap_value Q e o z f t) ∨ t=o ∨ t=e) ∧ K t e b ∧
      ap_value Q e o y f b ∧ Q y u ∧ ∀ z, S z → ¬ Q z u := by
  have sol := rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,M,D,P,w,k,l⟩)
  have live := pmx_live w.1 (ra_step w)
  have full := hs_exact_exchange_iff.mpr
    ⟨hs_exact_scan_build (rax_input.mpr ⟨e,K,L,sol⟩) live pin (ra_origin w),live⟩
  have s := (hs_exact_local_iff.mp full).1
  have values := script_sign_image fin (fun z t => ap_value Q e o z f t)
    (fun z _ => by
      obtain ⟨t,p,_⟩ := ap_total w z f
      exact ⟨t,p⟩)
    (fun _ _ _ _ p q => hs_local_unique s p q)
  obtain ⟨t,b,old,hit,_,fresh⟩ :=
    hs_unit_growth sol (T := fun _ => True) (Release.insert e (Release.insert o values))
      (.inr rfl) (fun t _ => by
        obtain ⟨b,h,_⟩ := (ac_total w t e).1
        exact ⟨b,(k t e b).mpr h,True.intro⟩)
  obtain ⟨_,_,_,_,_,sq,m⟩ := (k t e b).mp hit
  have eb := am_closed w m (am_closed w sq (ad_axis w sq))
  have nb : b≠o := fun eq => fresh o (.inl (.inr rfl)) (eq.symm ▸ am_refl)
  obtain ⟨j,ej,probe,only⟩ := (hs_local_probe s eb).resolve_left nb
  obtain ⟨u,ju,_⟩ := am_total w ej f
  obtain ⟨a,xa,_⟩ := ap_total w x e
  obtain ⟨v,bv,_⟩ := am_total w eb f
  obtain ⟨y,sum⟩ := (an_group w).reversible.toProbeSum.total a v
  obtain ⟨ya,yb⟩ := ap_coordinates w sum bv xa.1
  refine ⟨a,t,b,y,u,xa,ya,?_,hit,yb,(yb.2 ju).mpr probe,?_⟩
  · rcases old with (h|h)|h
    · exact .inl h
    · exact .inr (.inl h)
    exact .inr (.inr h)
  intro z sz zu
  obtain ⟨c,zc,_⟩ := ap_total w z f
  have cb := (only c zc.1).1.mp ((zc.2 ju).mp zu)
  subst c
  exact fresh b (.inl (.inl ⟨z,sz,zc⟩)) am_refl

/-- Two scalar readings are enough to compare every entry on both
    kernel faces, keeping the output name fixed. -/
theorem hs_repeat_cells (k : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (read : ∀ b, ap_value Q e o x y b ↔ ap_value Q e o u v b) (z : X) :
    (K x y z ↔ K u v z) ∧ (L x y z ↔ L u v z) := by
  constructor
  · refine (k x y z).trans (Iff.trans ?_ (k u v z).symm)
    exact ⟨fun ⟨b,p,h⟩ => ⟨b,(read b).mp p,h⟩,fun ⟨b,p,h⟩ => ⟨b,(read b).mpr p,h⟩⟩
  refine (l x y z).trans (Iff.trans ?_ (l u v z).symm)
  exact ⟨fun ⟨b,c,d,p,h⟩ => ⟨b,c,d,(read b).mp p,h⟩,
    fun ⟨b,c,d,p,h⟩ => ⟨b,c,d,(read b).mpr p,h⟩⟩

/-- From the named datum, for every finite record and every input x,
    construct an input y copying all the scalar comparisons in both
    orders and a probe touching y but none of the recorded inputs. -/
theorem hs_repeat_return (datum : Concise.ContactInput.datum Q) :
    ∃ e o f K L, pure_record K (pure_record L (
      rax_solution Q e K L ∧ hs_exact_local Q e o ∧
      (∀ S : X → Prop, Batch S → ∀ x, ∃ t b y u,
        ((∃ z, S z ∧ ap_value Q e o z f t) ∨ t=o ∨ t=e) ∧ K t e b ∧
        ap_value Q e o y f b ∧ Q y u ∧ (∀ z, S z → ¬ Q z u) ∧
        ∀ v, Aligned Q e v → (Q x v ↔ Q y v) ∧
          ∀ z, (K x v z ↔ K y v z) ∧ (L x v z ↔ L y v z) ∧
            (K v x z ↔ K v y z) ∧ (L v x z ↔ L v y z)) ∧
      ∀ Z T, pure_chain K L Z T → (VerifiedBit K T ↔ Z) ∧ (VerifiedBit L T ↔ Z))) := by
  obtain ⟨i,U,V,sol,pin⟩ := hs_exact_criterion.mp datum
  obtain ⟨j,g,N,A,B,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have live := pmx_live w.1 (ra_step w)
  have full := hs_exact_exchange_iff.mpr
    ⟨hs_exact_scan_build (rax_input.mpr ⟨i,U,V,sol⟩) live pin (ra_origin w),live⟩
  have s := (hs_exact_local_iff.mp full).1
  refine ⟨i,j,g,U,V,(au_both (rax_solution_iff.mp sol)).mpr ⟨sol,s,?_,hs_exact_readback sol⟩⟩
  intro S fin x
  obtain ⟨a,t,b,y,u,p,q,old,hit,yb,yu,miss⟩ := hs_repeat_fresh w pin k l fin x
  refine ⟨t,b,y,u,old,hit,yb,yu,miss,?_⟩
  intro v iv
  obtain ⟨agree,read⟩ := hs_repeat_axis s p q iv
  refine ⟨agree,?_⟩
  intro z
  obtain ⟨left,right⟩ := hs_repeat_cells k l (fun c => (read c).1) z
  exact ⟨left,right,hs_repeat_cells k l (fun c => (read c).2) z⟩

/-- One new positive entry while reproducing the reference on its
    line suffices. The forward direction supplies this for any old
    row and against any finite record, on the same carrier. -/
theorem hs_repeat_datum :
    Concise.ContactInput.datum Q ↔
    ∃ e o, hs_exact_local Q e o ∧
      ∀ S : X → Prop, Batch S → ∀ x, ∃ y u,
        Q y u ∧ (∀ z, S z → ¬ Q z u) ∧
        ∀ t, Aligned Q e t → (Q x t ↔ Q y t) := by
  constructor
  · intro datum
    obtain ⟨i,j,_,_,_,record⟩ := hs_repeat_return datum
    obtain ⟨_,s,fresh,_⟩ := pure_record_read (pure_record_read record)
    refine ⟨i,j,s,?_⟩
    intro S fin x
    obtain ⟨_,_,y,u,_,_,_,yu,miss,read⟩ := fresh S fin x
    exact ⟨y,u,yu,miss,fun t et => (read t et).1⟩
  rintro ⟨i,j,s,grow⟩
  obtain ⟨y,u,yu,no,read⟩ := grow _ (Release.single i) i
  obtain ⟨t,it,ti,_⟩ := hs_local_contact s
  have hit := s.1 _ _ ti
  exact hs_fold_pattern.mpr ⟨i,j,s,i,y,t,u,hit,(read t it).mp hit,yu,no i rfl⟩

#print axioms hs_repeat_axis
#print axioms hs_repeat_fresh
#print axioms hs_repeat_cells
#print axioms hs_repeat_return
#print axioms hs_repeat_datum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
