import OPCapLength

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

/-- Two bounded counts give the residue of H modulo Y by the
    equation H+b ≡ a. Both sides remain in the count domain. -/
def OPCapFoldAt (Q : X → X → Prop) (e o Y t H : X) : Prop :=
  ∃ a b, rc_count Q e o a ∧ rc_count Q e o b ∧
    Within Q e o a t ∧ Within Q e o b t ∧
    ∃ s, IntrinsicSum Q H b s ∧ CongruentCount Q e o Y s a

/-- Given J+H=K, interchange the two pieces for H and add
    them to the pieces for K. The common bound doubles. -/
theorem op_cap_fold_sub {Y J H K : X} (w : rw_marked Q e o f M D P)
    (hy : rc_count Q e o Y) (ny : ¬ SameRow Q Y o) (hj : rc_count Q e o J)
    (jh : IntrinsicSum Q J H K) (tt : IntrinsicSum Q t t u)
    (left : OPCapFoldAt Q e o Y t K) (right : OPCapFoldAt Q e o Y t H) :
    OPCapFoldAt Q e o Y u J := by
  obtain ⟨a,b,ha,hb,at',bt,s,kb,sa⟩ := left
  obtain ⟨c,d,hc,hd,ct,dt,v,hd',vc⟩ := right
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨x,ad⟩ := plus a d
  obtain ⟨y,bc⟩ := plus b c
  obtain ⟨z,jb⟩ := plus J b
  obtain ⟨i,zc⟩ := plus z c
  obtain ⟨l,sd⟩ := plus s d
  have zh := bezout_translate w jh (an_swap w jb) (an_swap w kb)
  have zv := az_rotate w zh hd' sd
  have li := residue_add_right w hy ny vc (count_add w hj hb jb) (an_swap w zv) (an_swap w zc)
  have lx := residue_add_right w hy ny sa hd sd ad
  exact ⟨x,y,count_add w ha hd ad,count_add w hb hc bc,
    op_limit_add w at' dt ad tt,op_limit_add w bt ct bc tt,
    i,az_rotate w jb bc zc,residue_trans w hy (residue_symm li) lx⟩

/-- Scaling the modulus and both inputs by q scales their shared
    remainder by q and leaves both quotients unchanged. -/
theorem op_cap_fold_residue {Y : X} (w : rw_marked Q e o f M D P)
    (hq : rc_count Q e o q) (nq : ¬ SameRow Q q o)
    (hr : rc_count Q e o r) (qr : am_mul Q e o q r Y)
    (xy : CongruentCount Q e o r x y)
    (qx : am_mul Q e o q x a) (qy : am_mul Q e o q y b) :
    CongruentCount Q e o Y a b := by
  obtain ⟨i,j,k,⟨hi,hk,kr,p,ri,pk⟩,hj,_,_,s,rj,sk⟩ := xy
  obtain ⟨v,hv,qk⟩ := cd_mul w hq hk
  obtain ⟨g,_,qp⟩ := cd_mul w hq (count_mul w hr hi ri)
  obtain ⟨l,_,qs⟩ := cd_mul w hq (count_mul w hr hj rj)
  have vy := op_growth_three_scale w hq nq kr qk qr
  exact ⟨i,j,v,⟨hi,hv,vy,g,am_compose w qr ri qp,ag_distrib w pk qp qk qx⟩,
    hj,hv,vy,l,am_compose w qr rj qs,ag_distrib w sk qs qk qy⟩

#print axioms OPCapFoldAt
#print axioms op_cap_fold_sub
#print axioms op_cap_fold_residue
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
