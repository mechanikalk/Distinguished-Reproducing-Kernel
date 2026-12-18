import RHPrimeDistinct

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop} {e o f i : X}

variable {x y n d m : X}

/-- If x = a+2 and y = b+2, a product of five forces 2b+ay = 1.
    One product then equals one, so a factor must be a unit. -/
theorem factor_five (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (two : IntrinsicSum Q e e n) (nn : am_mul Q e o n n d)
    (five : IntrinsicSum Q d e m) (xy : am_mul Q e o x y m) :
    SameRow Q x e ∨ SameRow Q y e := by
  have g := an_group w
  have hn := rc_succ (count_one w) two
  have live := roc_live w (count_mul w hn hn nn) five
  have split : ∀ {v : X}, rc_count Q e o v → (¬ SameRow Q v o) →
      SameRow Q v e ∨ ∃ a, rc_count Q e o a ∧ IntrinsicSum Q a n v := by
    intro v hv nv
    obtain ⟨k,hk,kv⟩ := (rc_cases hv).resolve_left nv
    rcases rc_cases hk with zero|⟨a,ha,ak⟩
    · exact .inl (am_rev ((rc_add_zero w zero).mp (an_swap w kv)))
    exact .inr ⟨a,ha,az_rotate w ak two kv⟩
  rcases split hx (fun h => live ((am_zero w xy).mpr (.inl h))) with one|⟨a,ha,ax⟩
  · exact .inl one
  rcases split hy (fun h => live ((am_zero w xy).mpr (.inr h))) with one|⟨b,hb,by'⟩
  · exact .inr one
  obtain ⟨p,ay,_⟩ := am_total w (am_star_axis w (rc_self w ha)) y
  obtain ⟨q,nb,_⟩ := am_total w (ad_axis w nn) b
  obtain ⟨r,ny,_⟩ := am_total w (ad_axis w nn) y
  have rp := ad_right w g (an_swap w ax) ny ay xy
  have dq := ag_distrib w (an_swap w by') nn nb ny
  obtain ⟨t,qp⟩ := g.reversible.toProbeSum.total q p
  have te := g.cancel (az_rotate w dq qp rp) five am_refl
  rcases count_partition w (count_mul w hn hb nb) (count_mul w ha hy ay)
      ((ag_rows w am_refl am_refl te).mp qp) with ⟨_,pe⟩|⟨qe,_⟩
  · exact .inr (factor_one w ha hy (am_move w ay am_refl am_refl pe)).2
  have ne := (factor_one w hn hb (am_move w nb am_refl am_refl qe)).1
  exact (am_one_live w (rc_injective w two
    (g.reversible.toProbeSum.zero (ra_origin w) e).1 ne)).elim

/-- The Gaussian prime 2+i and its norm 5 in the chosen orientation. -/
theorem prime_five (w : rw_marked Q e o f M D P) (hi : Turn Q e o i) :
    ∃ p n m d, IntrinsicSum Q e e n ∧ IntrinsicSum Q n i p ∧
      IntrinsicSum Q n n d ∧ IntrinsicSum Q d e m ∧
      NormAt Q e o p m ∧ PrimeEquation Q e o i p := by
  have g := an_group w
  have plus := g.reversible.toProbeSum.total
  obtain ⟨n,two⟩ := plus e e
  obtain ⟨p,ni⟩ := plus n i
  have hn := rc_succ (count_one w) two
  obtain ⟨d,nn,_⟩ := am_total w (am_star_axis w (rc_self w hn)) n
  have four := ad_right w g two am_one_left am_one_left nn
  obtain ⟨m,five⟩ := plus d e
  have one : Whole Q e o e := .inl (count_one w)
  have ie := am_one_right w (turn_axis w hi)
  have pm := (norm_squares w hi (.inl hn) one ie ni nn am_one_left five).1
  have live := roc_live w (count_mul w hn hn nn) five
  refine ⟨p,n,m,d,two,ni,four,five,pm,(prime_iff_atom w hi).mpr
    ⟨⟨n,e,i,.inl hn,one,ie,ni⟩,fun po => live ((norm_zero w pm).mpr po),?_,?_⟩⟩
  · intro unit
    have me := norm_unique w pm (unit_norm w hi unit)
    have dz := rc_injective w five (g.reversible.toProbeSum.zero (ra_origin w) e).1 me
    have nz := roc_live w (count_one w) two
    exact ((am_zero w nn).mp dz).elim nz nz
  intro x y hx hy xy
  obtain ⟨a,xa,ha⟩ := gaussian_norm w hi hx
  obtain ⟨b,yb,hb⟩ := gaussian_norm w hi hy
  rcases factor_five w ha hb two nn five (norm_mul w xa yb xy pm) with ae|be
  · obtain ⟨t,xt,mul⟩ := xa
    exact .inl ((unit_iff_norm w hi hx).mpr ⟨t,xt,am_move w mul am_refl am_refl ae⟩)
  obtain ⟨t,yt,mul⟩ := yb
  exact .inr ((unit_iff_norm w hi hy).mpr ⟨t,yt,am_move w mul am_refl am_refl be⟩)

#print axioms factor_five
#print axioms prime_five
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
