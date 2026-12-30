import ParticleWeights

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {e o f i j l m n p x y z A B C D E F G I J N W : X}

/-- Weight the four measured components and add the two parity sums. -/
def Blend (Q : X → X → Prop) (e o m B C D I J N W z : X) : Prop :=
  ∃ i j k l r s, am_mul Q e o m I i ∧ am_mul Q e o B J j ∧
    am_mul Q e o C N k ∧ am_mul Q e o D W l ∧
    IntrinsicSum Q i k r ∧ IntrinsicSum Q j l s ∧ IntrinsicSum Q r s z

theorem particle_blend_same (w : rw_marked Q e o f M D₀ P)
    (left : Blend Q e o m B C D I J N W x) (right : Blend Q e o m B C D I J N W y) :
    SameRow Q x y := by
  obtain ⟨_,_,_,_,_,_,mi,bj,cn,dw,ik,jl,rs⟩ := left
  obtain ⟨_,_,_,_,_,_,mi',bj',cn',dw',ik',jl',rs'⟩ := right
  have ii := am_congr w mi mi' am_refl am_refl
  have jj := am_congr w bj bj' am_refl am_refl
  have kk := am_congr w cn cn' am_refl am_refl
  have ll := am_congr w dw dw' am_refl am_refl
  have rr := (an_group w).single ((ag_rows w ii kk am_refl).mp ik) ik'
  have ss := (an_group w).single ((ag_rows w jj ll am_refl).mp jl) jl'
  exact (an_group w).single ((ag_rows w rr ss am_refl).mp rs) rs'

theorem particle_blend_add (w : rw_marked Q e o f M D₀ P)
    (left : Blend Q e o m B C D I J N W x) (right : Blend Q e o m B C D i j n p y)
    (ai : IntrinsicSum Q I i A) (bj : IntrinsicSum Q J j E)
    (cn : IntrinsicSum Q N n F) (dp : IntrinsicSum Q W p G) (xy : IntrinsicSum Q x y z) :
    Blend Q e o m B C D A E F G z := by
  obtain ⟨_,_,_,_,r,s,mI,bJ,cN,dW,ik,jl,rs⟩ := left
  obtain ⟨_,_,_,_,r',s',mi,bj',cn',dp',ik',jl',rs'⟩ := right
  obtain ⟨_,ma,_⟩ := am_total w (ad_axis w mI) A
  obtain ⟨_,be,_⟩ := am_total w (ad_axis w bJ) E
  obtain ⟨_,cf,_⟩ := am_total w (ad_axis w cN) F
  obtain ⟨_,dg,_⟩ := am_total w (ad_axis w dW) G
  obtain ⟨_,rr⟩ := (an_group w).reversible.toProbeSum.total r r'
  obtain ⟨_,ss⟩ := (an_group w).reversible.toProbeSum.total s s'
  exact ⟨_,_,_,_,_,_,ma,be,cf,dg,
    raq_medial w ik ik' (ag_distrib w ai mI mi ma) (ag_distrib w cn cN cn' cf) rr,
    raq_medial w jl jl' (ag_distrib w bj bJ bj' be) (ag_distrib w dp dW dp' dg) ss,
    raq_medial w rs rs' rr ss xy⟩

theorem particle_blend_scale (w : rw_marked Q e o f M D₀ P)
    (left : Blend Q e o m B C D I J N W x)
    (ai : am_mul Q e o l I A) (bj : am_mul Q e o l J E)
    (cn : am_mul Q e o l N F) (dp : am_mul Q e o l W G) (xy : am_mul Q e o l x y) :
    Blend Q e o m B C D A E F G y := by
  obtain ⟨a,b,c,d,r,s,mI,bJ,cN,dW,ac,bd,rs⟩ := left
  have rl := ad_axis w xy
  obtain ⟨_,la,_⟩ := am_total w rl a
  obtain ⟨_,lb,_⟩ := am_total w rl b
  obtain ⟨_,lc,_⟩ := am_total w rl c
  obtain ⟨_,ld,_⟩ := am_total w rl d
  obtain ⟨_,lr,_⟩ := am_total w rl r
  obtain ⟨_,ls,_⟩ := am_total w rl s
  exact ⟨_,_,_,_,_,_,raq_cross w ai mI la,raq_cross w bj bJ lb,
    raq_cross w cn cN lc,raq_cross w dp dW ld,
    ag_distrib w ac la lc lr,ag_distrib w bd lb ld ls,ag_distrib w rs lr ls xy⟩

#print axioms Blend
#print axioms particle_blend_same
#print axioms particle_blend_add
#print axioms particle_blend_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
