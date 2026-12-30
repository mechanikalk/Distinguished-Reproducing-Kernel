import BPoReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f n x y z : X}

/-- On a common odd clearing, an odd signed count needs exactly one
    more unit to reach a multiple of two. Combine the two extra units. -/
theorem bin_odd_add (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (cx : BPoClear Q e o n x) (cy : BPoClear Q e o n y)
    (ox : ¬ BPoMultiple Q e o n n x) (oy : ¬ BPoMultiple Q e o n n y)
    (xy : IntrinsicSum Q x y z) : BPoMultiple Q e o n n z := by
  have plus := (an_group w).reversible.toProbeSum.total
  have en : BPEven Q e o n n := bhc_signed (cd_self w prime.1)
  have next : ∀ a, Whole Q e o a → ¬ BPEven Q e o n a →
      ∃ b, IntrinsicSum Q a e b ∧ BPEven Q e o n b := by
    intro a ha oa
    obtain ⟨t,ht,nt,⟨i,hi,ti⟩,b,at',eb⟩ := bpo_crowd_label w prime.1 prime.2.1 ha
    obtain ⟨j,hj,jt⟩ := (rc_cases ht).resolve_left nt
    obtain ⟨k,ij⟩ := plus i j
    have ke := rc_injective w (defect_assoc w ij jt (an_swap w ti)) two am_refl
    rcases count_partition w hi hj ((ag_rows w am_refl am_refl ke).mp ij) with ⟨io,_⟩|⟨_,jo⟩
    · have tn := (rc_add_zero w io).mp ti
      exact False.elim (oa (bp_even_diff w eb en ((ag_rows w am_refl tn am_refl).mp at')))
    have et := (rc_add_zero w jo).mp (an_swap w jt)
    exact ⟨b,(ag_rows w am_refl et am_refl).mpr at',eb⟩
  obtain ⟨d,p,q,hd,od,dx,dy,hp,hq⟩ := bpo_clear_pair w prime cx cy
  obtain ⟨u,pu,eu⟩ := next p hp (fun ep => ox (bpo_convert w prime hd od dx ep))
  obtain ⟨v,qv,ev⟩ := next q hq (fun eq => oy (bpo_convert w prime hd od dy eq))
  obtain ⟨t,dz,_⟩ := am_total w (ad_axis w dx) z
  obtain ⟨s,uv⟩ := plus u v
  have tn := bp_grid w pu qv uv (ag_distrib w xy dx dy dz) two
  exact bpo_convert w prime hd od dz (bp_even_diff w (bp_even_add w eu ev uv) en tn)

#print axioms bin_odd_add
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
