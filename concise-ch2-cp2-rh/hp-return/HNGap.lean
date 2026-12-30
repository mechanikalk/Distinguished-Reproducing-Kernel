import HMReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g p s t u v x y z : X}

/-- Project both entries onto the unit before taking their difference. -/
def HNGap (Q : X → X → Prop) (e o x y a : X) : Prop :=
  ∃ u v, ap_value Q e o x e u ∧ ap_value Q e o y e v ∧ IntrinsicSum Q v a u

theorem hn_gap (w : rw_marked Q e o f M D P) (x y : X) :
    ∃ a, HNGap Q e o x y a := by
  obtain ⟨u,xu,_⟩ := ap_total w x e
  obtain ⟨v,yv,_⟩ := ap_total w y e
  obtain ⟨a,va⟩ := (an_group w).reversible.onto v u
  exact ⟨a,u,v,xu,yv,va⟩

theorem hn_gap_same (w : rw_marked Q e o f M D P)
    (one : HNGap Q e o x y a) (two : HNGap Q e o z t b)
    (xz : SameRow Q x z) (yt : SameRow Q y t) : SameRow Q a b := by
  obtain ⟨u,v,xu,yv,va⟩ := one
  obtain ⟨r,s,zr,ts,sb⟩ := two
  have ur := ap_unique w (ap_compat w xu xz am_refl am_refl) zr
  have vs := ap_unique w (ap_compat w yv yt am_refl am_refl) ts
  exact (an_group w).cancel ((ag_rows w vs am_refl ur).mp va) sb am_refl

theorem hn_gap_zero (w : rw_marked Q e o f M D P) (one : HNGap Q e o x y a)
    (agree : ∀ u v, ap_value Q e o x e u → ap_value Q e o y e v → SameRow Q u v) :
    SameRow Q a o := by
  obtain ⟨u,v,xu,yv,va⟩ := one
  have grp := an_group w
  exact grp.cancel va (grp.reversible.toProbeSum.zero (ra_origin w) v).2 (agree u v xu yv)

/-- A common scalar and addition act on differences of the readings. -/
theorem hn_gap_sum (w : rw_marked Q e o f M D P)
    (mul : am_mul Q e o p x a) (mul' : am_mul Q e o p y b)
    (add : IntrinsicSum Q a s u) (add' : IntrinsicSum Q b t v)
    (xs : HNGap Q e o x y c) (ss : HNGap Q e o s t d) (us : HNGap Q e o u v g) :
    ∃ m, am_mul Q e o p c m ∧ IntrinsicSum Q m d g := by
  obtain ⟨i,j,xi,yj,jc⟩ := xs
  obtain ⟨r,l,sr,tl,ld⟩ := ss
  obtain ⟨h,k,uh,vk,kg⟩ := us
  have rp := ad_axis w mul
  obtain ⟨q,pi,_⟩ := am_total w rp i
  obtain ⟨n,pj,_⟩ := am_total w rp j
  obtain ⟨m,pc,_⟩ := am_total w rp c
  have nm := ag_distrib w jc pj pc pi
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨_,qr⟩ := plus q r
  obtain ⟨_,nl⟩ := plus n l
  have qh := (ag_rows w am_refl am_refl
    (ap_unique w (ap_add w (ap_linear w xi mul pi) sr add qr) uh)).mp qr
  have nk := (ag_rows w am_refl am_refl
    (ap_unique w (ap_add w (ap_linear w yj mul' pj) tl add' nl) vk)).mp nl
  obtain ⟨_,lg⟩ := plus l g
  have rm := az_difference w qh (az_rotate w nk lg kg) nm
  exact ⟨m,pc,az_difference w rm lg ld⟩

#print axioms HNGap
#print axioms hn_gap
#print axioms hn_gap_same
#print axioms hn_gap_zero
#print axioms hn_gap_sum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
