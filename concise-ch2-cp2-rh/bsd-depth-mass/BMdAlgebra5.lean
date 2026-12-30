import BMdAlgebra1
import BMdAlgebra2

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}
variable {U U' Y Y' V V' W : X}

/-- Apply the induction comparisons on both cuts to the same
    p-free contributions. Before changing the cutoff we have
    qU ≤ (pb)V + dU. -/
theorem bmd_algebra_join (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (hH : rc_count Q e o h) (hd : IntrinsicSum Q h e d)
    (hc : rc_count Q e o c) (ch : IntrinsicSum Q c h p)
    (pp : am_mul Q e o p p q) (hb : rc_count Q e o b)
    (pb : am_mul Q e o p b r)
    (hU : rc_count Q e o U) (hU' : rc_count Q e o U')
    (hY' : rc_count Q e o Y')
    (hV : rc_count Q e o V) (hV' : rc_count Q e o V') (hW : rc_count Q e o W)
    (yu : Within Q e o Y U) (yy : Within Q e o Y' Y)
    (usd : ∃ r s, am_mul Q e o p U r ∧ am_mul Q e o p U' s ∧ IntrinsicSum Q s Y r)
    (ysd : ∃ r s t, am_mul Q e o p Y r ∧ am_mul Q e o p Y' s ∧
      IntrinsicSum Q s Y t ∧ Within Q e o r t)
    (vsd : ∃ r s t z, am_mul Q e o q V r ∧ am_mul Q e o q V' s ∧ am_mul Q e o c W t ∧
      IntrinsicSum Q s t z ∧ Within Q e o z r)
    (su : ∃ r s, am_mul Q e o p U' r ∧ am_mul Q e o b V' s ∧ Within Q e o r s)
    (sy : ∃ r s, am_mul Q e o p Y' r ∧ am_mul Q e o b W s ∧ Within Q e o r s)
    (qu : am_mul Q e o q U g) (du : am_mul Q e o d U y)
    (rv : am_mul Q e o r V t) (ty : IntrinsicSum Q t y s) :
    Within Q e o g s := by
  have hq := count_mul w hp hp pp
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨n,hn,qu'⟩ := cd_mul w hq hU'
  obtain ⟨m,hm,cy'⟩ := cd_mul w hc hY'
  obtain ⟨x,nm⟩ := plus n m
  obtain ⟨z,xy⟩ := plus x y
  have gz := bmd_algebra_loss w hH hd ch pp hU hY' yu yy usd ysd qu qu' cy' du nm xy
  obtain ⟨A,B,C,D',qv,qv',cw,bc,da⟩ := vsd
  have hx := count_add w hn hm nm
  obtain ⟨i,_,px⟩ := cd_mul w hp hx
  obtain ⟨j,_,ba⟩ := cd_mul w hb (count_mul w hq hV qv)
  have ij := bmd_algebra_transfer w hp hb hq hc hU' hY' hV' hW su sy qu' cy' nm px qv' cw bc da ba
  obtain ⟨k,_,pv⟩ := cd_mul w hp hV
  have bv := bhc_assoc w (aq_comm w pb (cd_axis w hb)) pv rv
  have pt := packet_commute w bv (bhc_assoc w pp pv qv) ba
  have xt := be_order w hp np hx (count_mul w (count_mul w hp hb pb) hV rv) px pt ij
  exact within_trans w gz (bds_harmonic_add w xt (bo_inside w) xy ty)

#print axioms bmd_algebra_join
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
