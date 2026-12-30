import BCnAverage

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P G : X → X → Prop}
variable {e o f l i j a s : X}

/-- With p the ordinary prefix, h the cleared reciprocal prefix,
    and a its running sum, l p + a = (i+1) h. -/
def BCnBackwardEdge (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (l i a : X) : Prop :=
  BOTotal Q e o (BSpSlice Q e o G l) i a ∧
  ∃ p h v z, BOScan Q e o G o i p ∧ BOScan Q e o (BSpSlice Q e o G l) o i h ∧
    am_mul Q e o l p v ∧ IntrinsicSum Q v a z ∧
    ∀ j, IntrinsicSum Q i e j → am_mul Q e o j h z

/-- At j = i+1 the new reciprocal prefix H satisfies
    j H = l s + a, where s is the new ordinary prefix. -/
theorem bcn_backward_edge (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hl : rc_count Q e o l)
    (hi : rc_count Q e o i) (ij : IntrinsicSum Q i e j)
    (div : CountDvd Q e o j l) (old : BCnBackwardEdge Q e o G l i a)
    (read : BOScan Q e o G o j s) :
    ∃ b H v q, BCnBackwardEdge Q e o G l j b ∧ IntrinsicSum Q a H b ∧
      am_mul Q e o l s v ∧ am_mul Q e o j H q ∧ IntrinsicSum Q v a q := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨mean,p,h,u,z,prev,first,lp,ua,last⟩ := old
  have hj := rc_succ hi ij
  obtain ⟨g,jg⟩ := data.1 j hj (roc_live w hi ij)
  obtain ⟨d,hd,jd⟩ := div
  obtain ⟨t,dg,_⟩ := am_total w (cd_axis w hd) g
  obtain ⟨H,ht⟩ := plus h t
  obtain ⟨b,aH⟩ := plus a H
  have hit : BSpSlice Q e o G l j t := ⟨d,g,hd,jd,jg,dg⟩
  have scan := bo_next hi first ij (.inl ⟨cd_zero w hj am_refl,t,hit,ht⟩)
  have total := bo_next hi mean ij (.inl ⟨cd_zero w hj am_refl,H,scan,aH⟩)
  obtain ⟨r,lg,_⟩ := am_total w (cd_axis w hl) g
  obtain ⟨v,ls,_⟩ := am_total w (cd_axis w hl) s
  obtain ⟨q,jH,_⟩ := am_total w (cd_axis w hj) H
  have ur := ag_distrib w (bk_next w data hi ij prev jg read) lp lg ls
  have zr := ag_distrib w ht (last j ij) (bhc_assoc w jd dg lg) jH
  have va := bp_swap w ua zr ur
  obtain ⟨Z,qH⟩ := plus q H
  refine ⟨b,H,v,q,⟨total,s,H,v,Z,read,scan,ls,az_rotate w va aH qH,?_⟩,aH,ls,jH,va⟩
  intro J jJ
  obtain ⟨V,JH,_⟩ := am_total w (cd_axis w (rc_succ hj jJ)) H
  exact am_move w JH am_refl am_refl (grp.single (ad_right w grp jJ jH am_one_left JH) qH)

#print axioms BCnBackwardEdge
#print axioms bcn_backward_edge
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
