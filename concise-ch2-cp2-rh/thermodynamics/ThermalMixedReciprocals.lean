import ThermalCutMoment

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Realize a moment and compare every other realization on rows. -/
theorem thermal_moment_exists (w : rw_marked Q e o f M D P)
    (rs : Aligned Q e s) (rt : Aligned Q e t) (a b : X) :
    ∃ m, CutMoment Q e o s t a b m ∧ ∀ n, CutMoment Q e o s t a b n → SameRow Q n m := by
  obtain ⟨i,sa,only⟩ := am_total w rs a
  obtain ⟨j,tb,also⟩ := am_total w rt b
  obtain ⟨m,ij⟩ := (an_group w).reversible.toProbeSum.total i j
  refine ⟨m,⟨i,j,sa,tb,ij⟩,?_⟩
  rintro n ⟨u,v,su,tv,uv⟩
  exact (an_group w).single ((ag_rows w (only u su) (also v tv) am_refl).mp uv) ij

/-- For a pair of reciprocal readings h t = k s = 1, averaging
    both gives a product larger than the unit by exactly
    ((k - h) v) ((t - s) u), with u + v = 1. -/
theorem thermal_mixed_reciprocals (w : rw_marked Q e o f M D P)
    (ht : am_mul Q e o h t e) (ks : am_mul Q e o k s e)
    (hk : ro_less Q e o h k) (st : ro_less Q e o s t)
    (pu : ro_positive Q e o u) (pv : ro_positive Q e o v) (uv : IntrinsicSum Q u v e)
    (high : CutMoment Q e o h k u v H) (low : CutMoment Q e o t s u v U) :
    ∃ d g i j z p, IntrinsicSum Q h d k ∧ IntrinsicSum Q s g t ∧
      am_mul Q e o d v i ∧ am_mul Q e o g u j ∧ am_mul Q e o i j z ∧
      am_mul Q e o H U p ∧ IntrinsicSum Q e z p ∧ ro_positive Q e o z ∧
      ro_less Q e o e p ∧ ¬ am_mul Q e o H U e := by
  obtain ⟨d,pd,hd⟩ := hk
  obtain ⟨g,pg,sg⟩ := st
  obtain ⟨i,dv,_⟩ := am_total w (am_star_axis w (ro_self w pd.1)) v
  obtain ⟨j,gu,_⟩ := am_total w (am_star_axis w (ro_self w pg.1)) u
  have rs := ad_axis w (am_reverse w ks)
  have hi := (thermal_moment_reduce w uv hd (am_one_right w (ad_axis w ht)) dv).mp high
  obtain ⟨_,_,tu,sv,add⟩ := low
  have sj := (thermal_moment_reduce w (an_swap w uv) sg (am_one_right w rs) gu).mp
    ⟨_,_,sv,tu,an_swap w add⟩
  have pi := ro_times w pd pv dv
  have pj := ro_times w pg pu gu
  have ri := am_star_axis w (ro_self w pi.1)
  obtain ⟨z,ij,_⟩ := am_total w ri j
  have pz := ro_times w pi pj ij
  obtain ⟨p,hu,_⟩ := am_total w (an_sum_axis w (ad_axis w ht) ri hi) U
  obtain ⟨a,hs,_⟩ := am_total w (ad_axis w ht) s
  obtain ⟨b,ds,_⟩ := am_total w (ad_axis w dv) s
  have ab := ad_right w (an_group w) hd hs ds ks
  obtain ⟨c,hg,_⟩ := am_total w (ad_axis w ht) g
  have hb := am_move w hg am_refl am_refl ((an_group w).cancel (ag_distrib w sg hs hg ht) ab am_refl)
  obtain ⟨x,hj,_⟩ := am_total w (ad_axis w ht) j
  obtain ⟨y,is',_⟩ := am_total w ri s
  have bx := am_compose w hb gu hj
  have by' := am_compose w (aq_comm w ds rs) dv (aq_comm w is' rs)
  have xy := ag_distrib w uv bx by' (am_one_right w (ad_axis w bx))
  have ez := az_expand w hi sj hu hs hj is' ij xy ab
  have ep : ro_less Q e o e p := ⟨z,pz,ez⟩
  exact ⟨d,g,i,j,z,p,hd,sg,dv,gu,ij,hu,ez,pz,ep,
    fun unit => ro_strict w ep (am_congr w unit hu am_refl am_refl)⟩

#print axioms thermal_moment_exists
#print axioms thermal_mixed_reciprocals
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
