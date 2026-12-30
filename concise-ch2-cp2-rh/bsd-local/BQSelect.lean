import BQThree
import BQHits
import BQTwo
import BQGrid
import BQTrace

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
variable {K L : X → X → X → Prop}


/-- At any prime away from two, the three distinct cells above the
    two live abscissas of the original chord rule out two affine hits. -/
theorem bq_away (w : rw_marked Q e o f M D P)
    (prime : CountPrime Q e o n) (two : IntrinsicSum Q e e n)
    (en : IntrinsicSum Q e n q) (nn : am_mul Q e o n n j)
    (first : FibrePoint Q e o c e q) (last : FibrePoint Q e o c n j)
    (hp : CountPrime Q e o p) (pn : ¬ SameRow Q p n)
    (count : BQCount Q e o p c b) : ¬ SameRow Q b q := by
  obtain ⟨u,v,r,ep,np,hu,up,hv,vp,hr,rp,vr,eu,nv,nr⟩ :=
    bq_three w prime two en nn first last hp pn
  obtain ⟨m,a,s,pp,read,ae⟩ := count
  have grid := (bq_grid w hp.1 hp.2.1 pp).2
  obtain ⟨x,hx,nx,xm,cx,_⟩ := grid e u (count_one w) hu ep up
  obtain ⟨y,hy,ny,ym,cy,_⟩ := grid n v prime.1 hv np vp
  obtain ⟨z,hz,nz,zm,cz,_⟩ := grid n r prime.1 hr np rp
  have tx : BQHit Q e o p c x := ⟨e,u,cx,eu⟩
  have ty : BQHit Q e o p c y := ⟨n,v,cy,nv⟩
  have tz : BQHit Q e o p c z := ⟨n,r,cz,nr⟩
  have xy := fun h => prime.2.2.1 (am_rev (bq_cell_unique w hp.1 cx cy h).1)
  have xz := fun h => prime.2.2.1 (am_rev (bq_cell_unique w hp.1 cx cz h).1)
  have yz := fun h => vr (bq_cell_unique w hp.1 cy cz h).2
  intro bq
  exact bq_hits w two (fun _ _ => bq_hit_move w) read
    hx nx xm tx hy ny ym ty hz nz zm tz xy xz yz (rc_injective w ae (an_swap w en) bq)

/-- Test the original reference before fitting the columns to each
    new prime. Exactly the prime two reproduces the measured count. -/
theorem bq_select (w : rw_marked Q e o f M D P)
    (prime : CountPrime Q e o n) (two : IntrinsicSum Q e e n)
    (en : IntrinsicSum Q e n q) (nn : am_mul Q e o n n j)
    (cube : hs_cube Q e o n c)
    (first : FibrePoint Q e o c e q) (last : FibrePoint Q e o c n j)
    (qz : IntrinsicSum Q q z o)
    (hp : CountPrime Q e o p) (count : BQCount Q e o p c b) :
    (SameRow Q b q ↔ SameRow Q p n) ∧
    (BIShift Q e o (HVNext Q e o (HVId e o) p) z e b ↔ SameRow Q p n) := by
  obtain ⟨k,nk,kc⟩ := cube
  have hc := count_mul w prime.1 (count_mul w prime.1 prime.1 nk) kc
  have same : SameRow Q b q ↔ SameRow Q p n := by
    constructor
    · intro bq
      rcases hs_row_cases w p n with pn|pn
      · exact pn
      exact (bq_away w prime two en nn first last hp pn count bq).elim
    intro pn
    have other := bq_two (c:=c) w ((ag_rows w am_refl am_refl pn).mpr two)
      ((ag_rows w am_refl pn am_refl).mpr en) (am_move w nn (am_rev pn) (am_rev pn) am_refl)
      ⟨k,am_move w nk (am_rev pn) (am_rev pn) am_refl,am_move w kc (am_rev pn) am_refl am_refl⟩
    obtain ⟨_,_,_,_,single⟩ := bq_count w hp.1 hp.2.1 hc
    exact am_trans (am_rev (single b count)) (single q other)
  have rz := az_diff_axis w (an_sum_axis w am_unit (cd_axis w prime.1) en) (am_null w) qz
  obtain ⟨_,ep⟩ := (an_group w).reversible.toProbeSum.total e p
  refine ⟨same,(bq_center w (cd_axis w hp.1) rz ep).trans (Iff.trans ?_ same)⟩
  exact ⟨fun bz => an_unique w (an_swap w bz) (an_swap w qz),
    fun bq => (ag_rows w bq am_refl am_refl).mpr qz⟩

#print axioms bq_away
#print axioms bq_select
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
