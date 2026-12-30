import BLoChain

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {E₀ : X → Prop}


/-- Read the offset from one by the same induction as the power. -/
theorem blo_power (w : rw_marked Q e o f M D P)
    (hg : rc_count Q e o g) (ge : IntrinsicSum Q g e p) (pv : rpow_at Q e o p j v) :
    ∃ a b, rc_count Q e o a ∧ am_mul Q e o g a b ∧ IntrinsicSum Q b e v := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have rg := cd_axis w hg
  refine (pv.2 (fun _ x => rc_count Q e o x ∧
    ∃ a b, rc_count Q e o a ∧ am_mul Q e o g a b ∧ IntrinsicSum Q b e x) ?_ ?_).2
  · intro _ x _ xe
    exact ⟨count_move w (count_one w) (am_rev xe),o,o,rc_null am_refl,
      am_zero_right w rg,an_swap w ((rc_add_zero w am_refl).mpr (am_rev xe))⟩
  rintro _ _ x y ⟨hx,a,b,ha,ga,be⟩ _ px
  obtain ⟨c,hc,gx⟩ := cd_mul w hg hx
  obtain ⟨d,xa⟩ := plus x a
  obtain ⟨l,_,gd⟩ := cd_mul w hg (count_add w hx ha xa)
  have cx := ad_right w grp ge gx am_one_left px
  exact ⟨count_mul w (rc_succ hg ge) hx px,d,l,count_add w hx ha xa,gd,
    defect_assoc w (ag_distrib w xa gx ga gd) be cx⟩

/-- With a positive previous depth the residual equals the unit
    triangle plus a whole multiple of the predecessor of the prime. -/
theorem blo_multiple (w : rw_marked Q e o f M D P)
    (hg : rc_count Q e o g) (ge : IntrinsicSum Q g e p)
    (ni : ¬ SameRow Q i o) (gq : rpow_at Q e o g i q) (pv : rpow_at Q e o p j v)
    (hb : rc_count Q e o b) (bq : am_mul Q e o b q u)
    (hx : Whole Q e o x) (ht : rc_count Q e o t)
    (ux : am_mul Q e o u x a) (vt : am_mul Q e o v t z) (az : IntrinsicSum Q a z r) :
    ∃ h l, Whole Q e o h ∧ am_mul Q e o g h l ∧ IntrinsicSum Q l t r := by
  obtain ⟨_,d,gd,_,dq⟩ := (rpow_cases gq).resolve_left (fun bad => ni bad.1)
  have hd := bmo_count w hg gd
  obtain ⟨k,hk,db⟩ := cd_mul w hd hb
  have gk := bhc_assoc w dq db (aq_comm w bq (cd_axis w (bmo_count w hg gq)))
  obtain ⟨y,kx,_⟩ := am_total w (cd_axis w hk) x
  have gy := bhc_assoc w gk kx ux
  obtain ⟨c,f',hc,gc,fe⟩ := blo_power w hg ge pv
  obtain ⟨s,hs,ct⟩ := cd_mul w hc ht
  obtain ⟨l,_,ft⟩ := cd_mul w (count_mul w hg hc gc) ht
  have gs := bhc_assoc w gc ct ft
  have lz := ad_right w (an_group w) fe ft am_one_left vt
  obtain ⟨h,ys⟩ := (an_group w).reversible.toProbeSum.total y s
  obtain ⟨m,gh,_⟩ := am_total w (cd_axis w hg) h
  exact ⟨h,m,whole_add w (whole_mul w (.inl hk) hx kx) (.inl hs) ys,gh,
    defect_assoc w (ag_distrib w ys gy gs gh) lz az⟩

#print axioms blo_power
#print axioms blo_multiple
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
