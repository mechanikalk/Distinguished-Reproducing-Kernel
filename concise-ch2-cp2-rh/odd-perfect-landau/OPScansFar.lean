import OPReadPaths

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

/-- Supply the two factors, all the marks, the two independent scans
    and the four actual paths from a bound alone at any given turn. -/
theorem op_scans_far (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hm : rc_count Q e o m) :
    ∃ x a b z p q g h j k u n r v, rc_count Q e o x ∧ Smaller Q e o m x ∧
      am_mul Q e o x x a ∧ IntrinsicSum Q a e b ∧ IntrinsicSum Q x i z ∧
      CountPrime Q e o p ∧ CountPrime Q e o q ∧ (¬ SameRow Q p q) ∧
      Smaller Q e o m p ∧ Smaller Q e o m q ∧
      PrimeEquation Q e o i g ∧ PrimeEquation Q e o i h ∧ NormAt Q e o g p ∧ NormAt Q e o h q ∧
      am_mul Q e o g h k ∧ am_mul Q e o g g j ∧ am_mul Q e o j h u ∧
      am_mul Q e o p q n ∧ am_mul Q e o p p r ∧ am_mul Q e o r q v ∧
      NormAt Q e o k n ∧ NormAt Q e o u v ∧ Divides Q e o i u z ∧
      (∃ c s t X₁ J₁ Y₁ K₁ A B C, DivisorRead Q e o n c s ∧
        PairTrace Q e o p q o t ∧ IntrinsicSum Q n e t ∧
        Via Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) o g k X₁ J₁ ∧
        Via Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) o h k Y₁ K₁ ∧
        am_mul Q e o k X₁ A ∧ am_mul Q e o k Y₁ B ∧ IntrinsicSum Q A B C ∧ IntrinsicSum Q t s C) ∧
      ∃ c s t X₂ J₂ Y₂ K₂ A B C, DivisorRead Q e o v c s ∧
        TripleTrace Q e o p p q o t ∧ IntrinsicSum Q v e t ∧
        CubePath Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) o g g h u X₂ J₂ ∧
        CubePath Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) o h g g u Y₂ K₂ ∧
        am_mul Q e o u X₂ A ∧ am_mul Q e o u Y₂ B ∧ IntrinsicSum Q A B C ∧ IntrinsicSum Q t s C := by
  obtain ⟨d,ee⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨x,a,b,z,p,q,r,v,g,h,j,k,u,hx,mx,_,xx,ae,xi,hp,hq,ne,mp,mq,pp,rq,_,
    hg,hh,gp,hq',gg,gh,_,jh,_,uv,uz,_⟩ := op_prime_cube_far w hi ee hm
  obtain ⟨n,kn,_⟩ := gaussian_norm w hi (gaussian_mul w hi hg.1 hh.1 gh)
  have pq := norm_mul w gp hq' gh kn
  refine ⟨x,a,b,z,p,q,g,h,j,k,u,n,r,v,hx,mx,xx,ae,xi,hp,hq,ne,mp,mq,
    hg,hh,gp,hq',gh,gg,jh,pq,pp,rq,kn,uv,uz,?_,?_⟩
  · obtain ⟨c,s,read,_⟩ := divisor_read_exists w (count_mul w hp.1 hq.1 pq) (aq_live w pq hp.2.1 hq.2.1)
    obtain ⟨t,tr,nt,⟨X₁,J₁,left⟩,⟨Y₁,K₁,right⟩,all⟩ :=
      op_diamond_scan w hi hp hq ne hg hh gp hq' gh kn read
    obtain ⟨_,A,B,C,ax,by',ab,ts⟩ := all X₁ J₁ Y₁ K₁ left right
    exact ⟨c,s,t,X₁,J₁,Y₁,K₁,A,B,C,read,tr,nt,left,right,ax,by',ab,ts⟩
  obtain ⟨c,s,read,_⟩ := divisor_read_exists w (count_mul w (count_mul w hp.1 hp.1 pp) hq.1 rq)
    (aq_live w rq (aq_live w pp hp.2.1 hp.2.1) hq.2.1)
  obtain ⟨t,vt,first,_,last,all⟩ := op_cube_scan w hi hp hq ne hg hh gp hq' gg jh pp rq read
  obtain ⟨X₂,J₂,left⟩ := first.2.1
  obtain ⟨Y₂,K₂,right⟩ := last.2.1
  obtain ⟨A,B,C,ax,by',ab,ts⟩ := all X₂ J₂ Y₂ K₂ left right
  exact ⟨c,s,t,X₂,J₂,Y₂,K₂,A,B,C,read,first.1,vt,left,right,ax,by',ab,ts⟩

#print axioms op_scans_far
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
