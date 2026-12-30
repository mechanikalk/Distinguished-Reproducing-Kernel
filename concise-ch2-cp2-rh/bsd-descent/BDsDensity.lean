import BDsPack
import BDsHarmonic
import BDsPeriod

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

/-- At endpoint t² each spacing i dividing t reads exactly t/i full
    periods. Multiplication by i therefore gives the same return t u.
    The disjoint columns bound the sum of these readings by t². -/
theorem bds_density (w : rw_marked Q e o f M D P) (hk : rc_count Q e o k) :
    ∃ b, rc_count Q e o b ∧ ∀ t u v, rc_count Q e o t → ¬ SameRow Q t o →
      BACovers Q e o b t → BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o t u →
      am_mul Q e o k u v → Within Q e o v t := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨j,kk⟩ := plus k k
  obtain ⟨b,hb,_,lower⟩ := bds_harmonic w (count_add w hk hk kk)
  refine ⟨b,hb,?_⟩
  intro t u v ht nt cover base ku
  let R := BSpRough Q e o t (BAOnes Q e)
  have data := bsp_rough_data w (ba_ones w) ht nt
  have hu := (bds_mono w ht nt ht ht (bo_inside w) base base).1
  obtain ⟨n,hn,tt⟩ := cd_mul w ht ht
  obtain ⟨r,hr,tu⟩ := cd_mul w ht hu
  let F := fun i y => BOScan Q e o (BKStride Q e o R i) o n y
  have rows : BOData Q e o F := bk_scan_data (R':=BKStride Q e o R) w
    (fun _ => bk_stride w data) (fun _ => bk_column w data) hn
  have rule : ∀ i y, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i b →
      F i y → rc_count Q e o y ∧ am_mul Q e o i y r := by
    intro i y hi ni ib read
    obtain ⟨q,hq,iq⟩ := cover i hi ni ib
    obtain ⟨m,hm,qt⟩ := cd_mul w hq ht
    have all := bds_stride w data hi ni hm (bhc_assoc w iq qt tt) read
    have qu := bds_period w ht nt hq qt base all
    exact ⟨count_mul w hq hu qu,bhc_assoc w iq qu tu⟩
  obtain ⟨s,scan⟩ := bo_exists w rows (rc_null am_refl) hb
  have sn := bds_pack w ht nt hb cover hn scan
  obtain ⟨a,ha,kr⟩ := cd_mul w hk hr
  obtain ⟨d,two⟩ := plus e e
  obtain ⟨p,aa⟩ := plus a a
  obtain ⟨z,ss⟩ := plus s s
  obtain ⟨h,nn⟩ := plus n n
  have dp := (ri_double w two).mpr aa
  have jr := am_compose w ((ri_double w two).mpr kk) kr dp
  have pz := lower F r s p rows hr rule scan jr z ss
  have ph := within_trans w pz (bds_harmonic_add w sn sn ss nn)
  have an' := be_order w (rc_succ (count_one w) two) (ri_two_live w two)
    ha hn dp ((ri_double w two).mpr nn) ph
  exact be_order w ht nt (count_mul w hk hu ku) ht (packet_commute w ku tu kr) tt an'

#print axioms bds_density
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
