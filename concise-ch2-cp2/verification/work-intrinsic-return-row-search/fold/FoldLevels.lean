import FoldOrthogonal
import SignedExactExchangeReturn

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

/-- The named datum is detected by two rows that agree at one
    positive entry and differ at another, together with the local laws. -/
theorem hs_fold_pattern :
    Concise.ContactInput.datum Q ↔ ∃ e o, hs_exact_local Q e o ∧
      ∃ x y t u, Q x t ∧ Q y t ∧ Q y u ∧ ¬ Q x u := by
  apply hs_exact_exchange_datum.trans
  constructor
  · rintro ⟨i,b,h⟩
    have s := (hs_exact_local_iff.mp h).1
    exact ⟨i,b,s,(hs_local_orthogonal s).2.mp h⟩
  rintro ⟨i,b,s,hit⟩
  exact ⟨i,b,(hs_local_orthogonal s).2.mpr hit⟩

/-- Both decoded faces return the same scalar pairing. At the compact
    face contact means minus one, at the reciprocal face it means one.
    The zero pairing is shared by the two nonblank points e and f. -/
theorem hs_fold_levels (datum : Concise.ContactInput.datum Q) :
    ∃ e o n f K L, pure_record K (pure_record L (
      rax_solution Q e K L ∧ DistinctAxis Q e ∧ IntrinsicSum Q e n o ∧ n≠e ∧
      e≠o ∧ f≠o ∧ ap_value Q e o e f o ∧
      (∀ R, (Equivalent R (Links K) ∨ Equivalent R (Links L)) →
        hs_exact_local R e o ∧ (∃ x y t u, R x t ∧ R y t ∧ R y u ∧ ¬ R x u) ∧
        (∀ x y z, ap_value R e o x y z ↔ ap_value Q e o x y z)) ∧
      (∀ x y, (Links K x y ↔ ap_value Q e o x y n) ∧
        (Links L x y ↔ ap_value Q e o x y e)) ∧
      ∀ Z T, pure_chain K L Z T → (VerifiedBit K T ↔ Z) ∧ (VerifiedBit L T ↔ Z))) := by
  obtain ⟨i,K,L,sol,pin⟩ := hs_exact_criterion.mp datum
  obtain ⟨b,f,M,D,P,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  obtain ⟨n,en,_⟩ := (an_group w).inverse i
  have neg := ap_scalar w (an_axis w en).1
  have kn : Links K n i :=
    ((hs_links_cells w k l).1 n i).mpr ((k n i b).mpr ⟨n,neg,b,b,en,am_zero_left,am_zero_left⟩)
  obtain ⟨miss,pos⟩ := hs_face_order sol
  have ne : n≠i := fun eq => miss (eq ▸ kn)
  have live := pmx_live w.1 (ra_step w)
  have zero := ra_origin w
  have full := hs_exact_exchange_iff.mpr
    ⟨hs_exact_scan_build (rax_input.mpr ⟨i,K,L,sol⟩) live pin zero,live⟩
  obtain ⟨y,_,_,ny,perp,_⟩ := hs_local_cross full
  have both (R : X → X → Prop) (side : Equivalent R (Links K) ∨ Equivalent R (Links L)) :
      hs_exact_local R i b ∧ (∃ x y t u, R x t ∧ R y t ∧ R y u ∧ ¬ R x u) ∧
      (∀ x y z, ap_value R i b x y z ↔ ap_value Q i b x y z) := by
    obtain ⟨sr,pr,_⟩ := hs_exact_decode sol pin R side
    obtain ⟨⟨_,r⟩,_⟩ := hs_exact_frame_return w k l side
    have live' := pmx_live r.1 (ra_step r)
    have ret := hs_exact_exchange_iff.mpr
      ⟨hs_exact_scan_build (rax_input.mpr ⟨i,K,L,sr⟩) live' pr (ra_origin r),live'⟩
    have s := (hs_exact_local_iff.mp ret).1
    refine ⟨s,(hs_local_orthogonal s).2.mp ret,?_⟩
    obtain ⟨a,_,_,_,_,w',k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sr)
    have ab := pr (rw_exact pr (am_null r)) (hs_shift_blank (ra_origin w') (ra_origin r))
    subst a
    exact fun _ _ _ => hs_decode_unique w' k' l' w k l
  have identify (R : X → X → Prop) (side : Equivalent R (Links K) ∨ Equivalent R (Links L))
      (c : X) (ci : R c i) (v : ap_value Q i b c i c) :
      ∀ x y, R x y ↔ ap_value Q i b x y c := by
    obtain ⟨s,_,agree⟩ := both R side
    obtain ⟨a,_,_,test⟩ := hs_local_contact s
    have ac := hs_local_unique s ((test c i).1.mp ci) ((agree c i c).mpr v)
    subst a
    exact fun x y => (test x y).1.trans (agree x y c)
  have left := identify (Links K) (.inl (fun _ _ => Iff.rfl)) n kn neg
  have right := identify (Links L) (.inr (fun _ _ => Iff.rfl)) i pos (ap_scalar w am_unit)
  exact ⟨i,b,n,y,K,L,(au_both (rax_solution_iff.mp sol)).mpr
    ⟨sol,pin,en,ne,fun eq => live (eq.symm ▸ zero),ny,perp,both,
      fun x y => ⟨left x y,right x y⟩,hs_exact_readback sol⟩⟩

/-- A closed instance records the two thresholds and a common
    nonblank orthogonal pair on both tables. -/
theorem hs_fold_levels_model :
    ∃ (Y : Type) (Q : Y → Y → Prop) (e o n f : Y) (K L : Y → Y → Y → Prop),
      pure_record K (pure_record L (
        rax_solution Q e K L ∧ IntrinsicSum Q e n o ∧ n≠e ∧ e≠o ∧ f≠o ∧
        ap_value (Links K) e o e f o ∧ ap_value (Links L) e o e f o ∧
        (∀ x y, (Links K x y ↔ ap_value Q e o x y n) ∧
          (Links L x y ↔ ap_value Q e o x y e)) ∧
        ∀ Z T, pure_chain K L Z T → (VerifiedBit K T ↔ Z) ∧ (VerifiedBit L T ↔ Z))) := by
  obtain ⟨Y,R,d⟩ := sgl_exists
  obtain ⟨i,b,n,y,U,V,record⟩ := hs_fold_levels d
  obtain ⟨sol,_,en,ne,nb,ny,perp,both,levels,read⟩ := pure_record_read (pure_record_read record)
  have left := (both (Links U) (.inl (fun _ _ => Iff.rfl))).2.2
  have right := (both (Links V) (.inr (fun _ _ => Iff.rfl))).2.2
  exact ⟨Y,R,i,b,n,y,U,V,(au_both (rax_solution_iff.mp sol)).mpr
    ⟨sol,en,ne,nb,ny,(left i y b).mpr perp,(right i y b).mpr perp,levels,read⟩⟩

#print axioms hs_fold_pattern
#print axioms hs_fold_levels
#print axioms hs_fold_levels_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
