import RHBasisDouble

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

/-- With v=2j+1 and q=p+1, add the contribution of pjv
    to the previous identity. Thus 2b+δu=(h+pj)v. -/
theorem basis_swing (w : rw_marked Q e o f M D P)
    (jd : IntrinsicSum Q j d n) (ns : IntrinsicSum Q n j s)
    (jk : IntrinsicSum Q j e k) (jv : IntrinsicSum Q j k v)
    (db : am_mul Q e o d s b) (ju : am_mul Q e o j k u)
    (ng : IntrinsicSum Q n n g) (nh : am_mul Q e o n g h)
    (hh : IntrinsicSum Q h h β) (pq : IntrinsicSum Q p e q)
    (qb : IntrinsicSum Q q e β) (qq : IntrinsicSum Q q q δ)
    (pj : am_mul Q e o p j μ) (hm : IntrinsicSum Q h μ x)
    (xv : am_mul Q e o x v y) (du : am_mul Q e o δ u z)
    (bb : IntrinsicSum Q b b ρ) : IntrinsicSum Q ρ z y := by
  have group := an_group w
  have add := group.reversible.toProbeSum.total
  have rj := ad_axis w ju
  have rp := ad_axis w pj
  have rh := am_closed w nh (an_sum_axis w (ad_axis w nh) (ad_axis w nh) ng)
  obtain ⟨σ,uu⟩ := add u u
  obtain ⟨_,bz⟩ := add ρ σ
  obtain ⟨_,hv,_⟩ := am_total w rh v
  have zm := basis_double w jd ns jk jv db ju ng nh hh pq qb pj hv bb uu bz
  obtain ⟨_,mu,_⟩ := am_total w (am_closed w pj rj) v
  obtain ⟨r,jr,_⟩ := am_total w rj v
  obtain ⟨l,kk⟩ := add k k
  have vl := (rc_add_step w jk (an_swap w jv)).mp kk
  obtain ⟨_,jl',_⟩ := am_total w rj l
  have js := (ag_rows w am_refl am_refl (group.single (ag_distrib w kk ju ju jl') uu)).mp
    (ag_distrib w vl jr (am_one_right w rj) jl')
  obtain ⟨_,ps,_⟩ := am_total w rp σ
  have join := az_rotate w zm
    (ag_distrib w (an_swap w js) pj (contact_path w pj jr mu) ps)
    (ad_right w group hm hv mu xv)
  obtain ⟨_,pu,_⟩ := am_total w rp u
  obtain ⟨_,qu,_⟩ := am_total w (an_sum_axis w rp am_unit pq) u
  have uq := an_swap w (ad_right w group pq pu am_one_left qu)
  have dz := raq_medial w uq uq uu (ag_distrib w uu pu pu ps) (ad_right w group qq qu qu du)
  exact az_rotate w bz dz join

/-- αs=γd+h+pj, by α=γ+2n and s=n+j, d=n−j. -/
theorem basis_offset (w : rw_marked Q e o f M D P)
    (jd : IntrinsicSum Q j d n) (ns : IntrinsicSum Q n j s)
    (nh : am_mul Q e o n g h) (cg : IntrinsicSum Q γ g α)
    (ac : IntrinsicSum Q α γ p) (pj : am_mul Q e o p j μ)
    (hm : IntrinsicSum Q h μ x) (cd : am_mul Q e o γ d ρ)
    (as' : am_mul Q e o α s σ) : IntrinsicSum Q ρ x σ := by
  have group := an_group w
  have rα := ad_axis w as'
  have rγ := ad_axis w cd
  obtain ⟨_,cn,_⟩ := am_total w rγ n
  obtain ⟨_,an',_⟩ := am_total w rα n
  obtain ⟨i,cj,_⟩ := am_total w rγ j
  obtain ⟨l,aj,_⟩ := am_total w rα j
  obtain ⟨_,hi⟩ := group.reversible.toProbeSum.total h i
  have cv := ad_right w group cg cn (aq_comm w nh (az_diff_axis w rγ rα cg)) an'
  have mid := az_rotate w (ag_distrib w (an_swap w jd) cd cj cn) (an_swap w hi) cv
  have last := defect_assoc w hi (ad_right w group (an_swap w ac) cj aj pj) hm
  exact az_rotate w mid last (ag_distrib w ns an' aj as')

#print axioms basis_swing
#print axioms basis_offset
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
