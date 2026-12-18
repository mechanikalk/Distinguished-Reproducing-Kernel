import RHResidualCover
import RHResidualLimit

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}

/-- Every prime step can be read in both tables. Choose the actual
    diagonal and mixed entries as witnesses for the two ratios. -/
theorem residual_prime_edge (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hp : PrimeEquation Q e o i p) (hq : Gaussian Q e o i q) (nq : ¬ SameRow Q q o)
    (pq : am_mul Q e o p q b) (pn : NormAt Q e o p n) :
    ReadingEdge Q e o S K L q b n := by
  have cov := (residual_prime_iff w hi eq hq nq).mpr ⟨p,hp,pq⟩
  have nb := aq_live w pq hp.2.1 nq
  obtain ⟨x,_,_,_,qx,_⟩ := am_inverse w (gaussian_axis w hq) nq
  obtain ⟨y,_,_,_,by',_⟩ := am_inverse w (am_closed w pq (gaussian_axis w hq)) nb
  obtain ⟨r,_,_,_,pr,_⟩ := am_inverse w (ad_axis w pq) hp.2.1
  obtain ⟨t,rt,pt,_⟩ := am_star_total w (ad_axis w pq)
  obtain ⟨_,tb,_⟩ := am_total w rt b
  have nr := (prime_returns w hi hp hq nq pq pt pr pn tb).2.2.1
  obtain ⟨c,cc,_⟩ := (ac_total w x x).1
  obtain ⟨d,dd,_⟩ := (ac_total w y y).1
  obtain ⟨⟨k,kk,_⟩,l,ll,_⟩ := ac_total w x y
  have cx := (k' x x c).mpr cc
  have dy := (k' y y d).mpr dd
  have kx := (k' x y k).mpr kk
  have lx := (l' x y l).mpr ll
  obtain ⟨a,xx,_⟩ := ap_total w x x
  obtain ⟨j,yy,_⟩ := ap_total w y y
  obtain ⟨u,xy,_⟩ := ap_total w x y
  exact ⟨t,r,⟨(eq q).mpr hq,cov,x,y,c,d,k,l,qx,by',cx,dy,kx,lx,
    ⟨x,x,y,a,u,cx,kx,lx,xx,xy,mixed_ratio w qx by' pq pt xx xy⟩,
    ⟨y,x,y,j,u,dy,kx,lx,yy,xy,mixed_inverse w qx by' pq pr yy xy⟩⟩,nr⟩

/-- The same parameter gives a genuine path zero and a nonreal point on
    the line. The construction applies to every internal Gaussian prime. -/
theorem residual_prime_root (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n) :
    ∃ s c z d, Casimir Q e o s c ∧ IntrinsicSum Q c e z ∧
      IntrinsicSum Q e z d ∧ IntrinsicSum Q n d o ∧
      PathTrace Q e o S K L z p o ∧ TraceApproach Q e o S K L s ∧
      Aligned Q e s ∧ (¬ am_star Q e o s s) ∧ Critical Q e o s := by
  have rp := gaussian_axis w hp.1
  obtain ⟨r,_,_,_,pr,_⟩ := am_inverse w rp hp.2.1
  obtain ⟨t,pt,_⟩ := id pn
  obtain ⟨s,c,z,d,_,cs,shift,ez,_,_,nd⟩ := prime_root w pt pr pn
  have edge := residual_prime_edge w hi eq k' l' hp (unit_one w hi).1 (am_one_live w)
    (am_one_right w rp) pn
  have rn := norm_aligned w pn
  have rz := az_diff_axis w am_unit (az_diff_axis w rn (am_null w) nd) ez
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have one : NormStep Q e o z n e e o d :=
    ⟨z,n,am_one_right w rz,ez,am_one_right w rn,nd⟩
  have start : Columns Q e o S K L z e e e o e := fun _ init _ => init
  have path : PathTrace Q e o S K L z p o :=
    ⟨o,d,e,e,columns_step start edge one (second_start w rz rn),o,(zero e).1,(zero o).1⟩
  exact ⟨s,c,z,d,cs,shift,ez,nd,path,residual_approach w cs shift path,
    residual_trace w hi eq k' l' cs shift path am_refl⟩

#print axioms residual_prime_edge
#print axioms residual_prime_root
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
