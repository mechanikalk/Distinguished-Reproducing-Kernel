import BQrGate

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f k : X}

/-- A single cutoff works for every later support and endpoint.
    Each surviving nonunit avoids every prime of the cutoff itself. -/
theorem bqr_sparse (w : rw_marked Q e o f M D P) (hk : rc_count Q e o k) :
    ∃ b, rc_count Q e o b ∧ ∀ r t n u v, rc_count Q e o r → Within Q e o b r →
      BACovers Q e o r t → rc_count Q e o n → Within Q e o b n →
      BOScan Q e o (BFsKeep Q o (BQrOuter Q e o t) (BAOnes Q e)) o n u →
      am_mul Q e o k u v → Within Q e o v n := by
  obtain ⟨b,hb,nb,_,small⟩ := bds_sparse w hk (count_one w)
  have data := bsp_rough_data w (ba_ones w) hb nb
  refine ⟨b,hb,?_⟩
  intro r t n u v _ br cover hn bn scan ku
  have bt := cover b hb nb br
  have above : ∃ x, BOScan Q e o (BSpRough Q e o b (BAOnes Q e)) o n x ∧
      Within Q e o u x := by
    refine scan (fun i a => ∃ x, BOScan Q e o (BSpRough Q e o b (BAOnes Q e)) o i x ∧
      Within Q e o a x) (fun _ a io ao => ⟨a,bo_start io ao,bo_inside w⟩) ?_
    rintro i j a c hi ⟨x,prev,ax⟩ ij step
    have hj := rc_succ hi ij
    obtain ⟨hit,d,jd,ad⟩ := step.resolve_right (fun miss => miss.1 (cd_zero w hj am_refl))
    obtain ⟨y,jy⟩ := data.1 j hj (roc_live w hi ij)
    have dy : Within Q e o d y := by
      rcases jd with ⟨outer,de⟩|⟨_,doo⟩
      · have keep : BSpAvoid Q e o b j :=
          fun p hp pj pb => outer.1 p hp pj (cd_trans w pb bt)
        have ye := (jy.resolve_left (fun miss => miss.1 keep)).2
        exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_trans de (am_rev ye))⟩
      have hy : rc_count Q e o y := Or.elim jy (fun miss => rc_null miss.2)
        (fun yes => count_move w (count_one w) (am_rev yes.2))
      exact ⟨y,hy,an_swap w ((rc_add_zero w doo).mpr am_refl)⟩
    obtain ⟨z,xy⟩ := (an_group w).reversible.toProbeSum.total x y
    exact ⟨z,bo_next hi prev ij (.inl ⟨hit,y,jy,xy⟩),bds_harmonic_add w ax dy ad xy⟩
  obtain ⟨x,read,ux⟩ := above
  obtain ⟨z,kx,_⟩ := am_total w (cd_axis w hk) x
  exact within_trans w (be_mono w hk ux ku kx) (small n x z hn bn read kx)

#print axioms bqr_sparse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
