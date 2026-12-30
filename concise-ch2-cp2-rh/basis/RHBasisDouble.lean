import RHBasisFactors

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c a' b' c' d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W : X → X → Prop} {I J N : X → Prop}
variable {F G H : (X → X → Prop) → X → Prop}

variable {α β γ δ ρ σ τ ε θ ν μ ξ η φ ψ χ : X}

/-- b=(n−j)(n+j) and u=j(j+1) give b+u=n²+j.
    This difference of squares also applies when j exceeds n. -/
theorem basis_square (w : rw_marked Q e o f M D P)
    (jd : IntrinsicSum Q j d n) (ns : IntrinsicSum Q n j s)
    (jk : IntrinsicSum Q j e k) (db : am_mul Q e o d s b)
    (nn : am_mul Q e o n n ρ) (ju : am_mul Q e o j k u)
    (nj : IntrinsicSum Q ρ j x) : IntrinsicSum Q b u x := by
  have rn := ad_axis w nn
  have rj := ad_axis w ju
  obtain ⟨_,nt,_⟩ := am_total w rn s
  obtain ⟨_,js,_⟩ := am_total w rj s
  obtain ⟨_,nq,_⟩ := am_total w rn j
  obtain ⟨_,jj,_⟩ := am_total w rj j
  have bn := az_difference w (ad_right w (an_group w) jd js db nt)
    (an_swap w (ag_distrib w ns nn nq nt))
    (ag_distrib w ns (aq_comm w nq rj) jj js)
  exact az_rotate w bn (ag_distrib w jk jj (am_one_right w rj) ju) nj

/-- If z=2b+2u then z+pj=h(2j+1), since p+2=2h. -/
theorem basis_double (w : rw_marked Q e o f M D P)
    (jd : IntrinsicSum Q j d n) (ns : IntrinsicSum Q n j s)
    (jk : IntrinsicSum Q j e k) (jv : IntrinsicSum Q j k v)
    (db : am_mul Q e o d s b) (ju : am_mul Q e o j k u)
    (ng : IntrinsicSum Q n n g) (nh : am_mul Q e o n g h)
    (hh : IntrinsicSum Q h h β) (pq : IntrinsicSum Q p e q)
    (qb : IntrinsicSum Q q e β) (pj : am_mul Q e o p j μ)
    (hv : am_mul Q e o h v ν)
    (bb : IntrinsicSum Q b b ρ) (uu : IntrinsicSum Q u u σ)
    (bz : IntrinsicSum Q ρ σ z) : IntrinsicSum Q z μ ν := by
  have group := an_group w
  have add := group.reversible.toProbeSum.total
  obtain ⟨a,nn,_⟩ := am_total w (ad_axis w nh) n
  obtain ⟨x,nj⟩ := add a j
  obtain ⟨r,jj⟩ := add j j
  have bu := basis_square w jd ns jk db nn ju nj
  have xx := raq_medial w bb uu bu bu bz
  have hr := raq_medial w nj nj (ag_distrib w ng nn nn nh) jj xx
  have rh := ad_axis w hv
  obtain ⟨_,hj,_⟩ := am_total w rh j
  obtain ⟨_,hk,_⟩ := am_total w rh k
  obtain ⟨_,bj,_⟩ := am_total w (an_sum_axis w rh rh hh) j
  have bh := defect_assoc w (ad_right w group hh hj hj bj)
    (ag_distrib w jk hj (am_one_right w rh) hk) (ag_distrib w jv hj hk hv)
  obtain ⟨_,qj,_⟩ := am_total w (an_sum_axis w (ad_axis w pj) am_unit pq) j
  have pr := az_rotate w (ad_right w group pq pj am_one_left qj) jj
    (ad_right w group qb qj am_one_left bj)
  exact defect_assoc w hr (an_swap w pr) (an_swap w bh)

#print axioms basis_square
#print axioms basis_double
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
