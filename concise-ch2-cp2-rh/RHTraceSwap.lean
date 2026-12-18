import RHColumns
import RHFourSwap
import RHInterior

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f i z n m p a c s b g r l : X}
variable {S : X → Prop} {K L : X → X → X → Prop}

/-- The two orders n,n,m,m and n,m,n,m share the first and last edges.
    Their trace difference is z times the square of the norm gap. -/
theorem trace_order_gap (w : rw_marked Q e o f M D P)
    (rz : Aligned Q e z) (rn : Aligned Q e n) (rm : Aligned Q e m)
    (ep : ReadingEdge Q e o S K L e p n)
    (pa : ReadingEdge Q e o S K L p a n) (as' : ReadingEdge Q e o S K L a s m)
    (pc : ReadingEdge Q e o S K L p c m) (cs : ReadingEdge Q e o S K L c s n)
    (sb : ReadingEdge Q e o S K L s b m)
    (gap : IntrinsicSum Q n g m) (zg : am_mul Q e o z g r) (rg : am_mul Q e o r g l) :
    ∃ t d, PathTrace Q e o S K L z b t ∧ PathTrace Q e o S K L z b d ∧ IntrinsicSum Q d l t := by
  have start : Columns Q e o S K L z e e e o e := fun _ init _ => init
  obtain ⟨u,h,one⟩ := norm_step_total w rz rn e e
  have head := columns_step start ep one (second_start w rz rn)
  obtain ⟨x,j,two⟩ := norm_step_total w rz rn u h
  obtain ⟨y,k,three⟩ := norm_step_total w rz rm x j
  obtain ⟨A,_,four⟩ := norm_step_total w rz rm y k
  obtain ⟨v,f',rev⟩ := norm_step_total w rz rm u h
  obtain ⟨x',j',next⟩ := norm_step_total w rz rn v f'
  obtain ⟨B,_,last⟩ := norm_step_total w rz rm x' j'
  -- The second column starts at the unit pair after the shared first step.
  obtain ⟨C,H,four'⟩ := norm_step_total w rz rm v f'
  obtain ⟨V,G,rev'⟩ := norm_step_total w rz rm e e
  obtain ⟨U,J,next'⟩ := norm_step_total w rz rn V G
  obtain ⟨F,T,last'⟩ := norm_step_total w rz rm U J
  have first := columns_step (columns_step (columns_step head pa two one) as' three rev) sb four four'
  have second := columns_step (columns_step (columns_step head pc rev rev') cs next next') sb last last'
  obtain ⟨t,left⟩ := diagonal_total w A C H
  obtain ⟨d,right⟩ := diagonal_total w B F T
  obtain ⟨_,mg,_⟩ := am_total w rm g
  exact ⟨t,d,⟨_,_,_,_,first,left⟩,⟨_,_,_,_,second,right⟩,
    four_swap w one two three four rev next last one rev four' rev' next' last'
      ((last_diagonal w four').mp left) ((last_diagonal w last').mp right) gap mg zg gap rg⟩

/-- Two primes with different norms give actual paths to the same
    endpoint p²q². Their traces can agree only at zero shift. -/
theorem trace_witness (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (rz : Aligned Q e z) :
    ∃ b t d, PathTrace Q e o S K L z b t ∧ PathTrace Q e o S K L z b d ∧ (t = d → z = o) := by
  obtain ⟨p,q,n,m,hp,hq,pn,qm,diff⟩ := distinct_primes w pin hi
  have rp := gaussian_axis w hp.1
  have rq := gaussian_axis w hq.1
  obtain ⟨a,pp,_⟩ := am_total w rp p
  obtain ⟨c,qp,_⟩ := am_total w rq p
  obtain ⟨s,qa,_⟩ := am_total w rq a
  have pc := packet_commute w qp pp qa
  obtain ⟨b,qs,_⟩ := am_total w rq s
  have ha := gaussian_mul w hi hp.1 hp.1 pp
  have hc := gaussian_mul w hi hq.1 hp.1 qp
  have hs := gaussian_mul w hi hq.1 ha qa
  have na : ¬ SameRow Q a o := fun h => ((am_zero w pp).mp h).elim hp.2.1 hp.2.1
  have nc : ¬ SameRow Q c o := fun h => ((am_zero w qp).mp h).elim hq.2.1 hp.2.1
  have ns : ¬ SameRow Q s o := fun h => ((am_zero w qa).mp h).elim hq.2.1 na
  have ep := edge_of_prime w pin hi eq k' l' hp (unit_one w hi).1 (am_one_live w)
    (am_one_right w rp) pn
  have pa := edge_of_prime w pin hi eq k' l' hp hp.1 hp.2.1 pp pn
  have as' := edge_of_prime w pin hi eq k' l' hq ha na qa qm
  have pc' := edge_of_prime w pin hi eq k' l' hq hp.1 hp.2.1 qp qm
  have cs := edge_of_prime w pin hi eq k' l' hp hc nc pc pn
  have sb := edge_of_prime w pin hi eq k' l' hq hs ns qs qm
  have group := an_group w
  have rn := norm_aligned w pn
  have rm := norm_aligned w qm
  obtain ⟨g,gap⟩ := group.reversible.onto n m
  have ng : ¬ SameRow Q g o := fun h => diff ((rc_add_zero w h).mp gap)
  obtain ⟨_,zg,_⟩ := am_total w rz g
  obtain ⟨_,rg,_⟩ := am_total w (am_closed w zg (az_diff_axis w rn rm gap)) g
  obtain ⟨t,d,left,right,delta⟩ := trace_order_gap w rz rn rm ep pa as' pc' cs sb gap zg rg
  refine ⟨b,t,d,left,right,?_⟩
  intro same
  subst t
  have zero := group.cancel delta (group.reversible.toProbeSum.zero (ra_origin w) d).2 am_refl
  have ro := ((am_zero w rg).mp zero).resolve_right ng
  exact pin (rw_exact pin (am_null w)) (((am_zero w zg).mp ro).resolve_right ng)

#print axioms trace_order_gap
#print axioms trace_witness
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
