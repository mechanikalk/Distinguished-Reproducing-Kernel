import BSzReturn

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

theorem bmo_count (w : rw_marked Q e o f M D P) (ha : rc_count Q e o a)
    (ax : rpow_at Q e o a k x) : rc_count Q e o x :=
  ax.2 (fun _ t => rc_count Q e o t)
    (fun _ _ _ te => count_move w (count_one w) (am_rev te))
    (fun _ _ _ _ ih _ mul => count_mul w ha ih mul)

theorem bmo_pow (w : rw_marked Q e o f M D P) (ha : rc_count Q e o a)
    (hk : rc_count Q e o k) :
    ∃ x, rpow_at Q e o a k x ∧ rc_count Q e o x := by
  obtain ⟨x,_,ax,_⟩ := rpow_total w (cd_axis w ha) hk
  exact ⟨x,ax,bmo_count w ha ax⟩

/-- For a+r=b and x+s=y, the gap from ax to by splits as as+ry.
    Both summands are counts. -/
theorem bmo_mul (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hy : rc_count Q e o y)
    (ab : Within Q e o a b) (xy : Within Q e o x y)
    (ax : am_mul Q e o a x u) (by' : am_mul Q e o b y v) :
    Within Q e o u v := by
  obtain ⟨r,hr,ar⟩ := ab
  obtain ⟨s,hs,xs⟩ := xy
  obtain ⟨t,_,ay⟩ := cd_mul w ha hy
  obtain ⟨p,hp,as'⟩ := cd_mul w ha hs
  obtain ⟨q,hq,ry⟩ := cd_mul w hr hy
  exact within_trans w (show Within Q e o u t from ⟨p,hp,ag_distrib w xs ax as' ay⟩)
    ⟨q,hq,ad_right w (an_group w) ar ay ry by'⟩

/-- Compare the two power graphs along the same exponent steps. -/
theorem bmo_mono (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) (ab : Within Q e o a b)
    (ax : rpow_at Q e o a k x) (by' : rpow_at Q e o b k y) :
    Within Q e o x y := by
  refine rpow_induct ax (fun j u => ∀ v, rpow_at Q e o b j v → Within Q e o u v)
    ?_ ?_ y by'
  · intro j u jo ue v bv
    have ve := (rpow_zero_iff w (cd_axis w hb) jo).mp bv
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_trans ue (am_rev ve))⟩
  intro j l u t au ih jl at' v bv
  obtain ⟨s,_,bs,_⟩ := rpow_total w (cd_axis w hb) (rpow_count au)
  exact bmo_mul w ha (bmo_count w hb bs) ab (ih s bs) at' ((rpow_step w bs jl).mp bv)

theorem bmo_live (w : rw_marked Q e o f M D P) (na : ¬ SameRow Q a o)
    (ax : rpow_at Q e o a k x) : ¬ SameRow Q x o := by
  exact ax.2 (fun _ t => ¬ SameRow Q t o)
    (fun _ _ _ te to' => am_one_live w (am_trans (am_rev te) to'))
    (fun _ _ _ _ live _ mul => aq_live w mul na live)

/-- Read the order of the bases back from any positive power. -/
theorem bmo_order (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (hl : rc_count Q e o l) (lk : IntrinsicSum Q l e k)
    (ax : rpow_at Q e o a k x) (by' : rpow_at Q e o b k y)
    (xy : Within Q e o x y) : Within Q e o a b := by
  rcases bds_bound w (.inl ha) hb with lt|ab
  · obtain ⟨g,hg,ng,bg⟩ := lt
    have na := fun ao => ng (ro_proper w (roc_nonnegative w hb) (roc_nonnegative w hg)
      ((ag_rows w am_refl am_refl ao).mp bg)).2
    obtain ⟨u,au,hu⟩ := bmo_pow w ha hl
    obtain ⟨v,bv,_⟩ := bmo_pow w hb hl
    obtain ⟨z,_,bu⟩ := cd_mul w hb hu
    have yz := be_mono w hb (bmo_mono w hb ha ⟨g,hg,bg⟩ bv au)
      ((rpow_step w bv lk).mp by') bu
    exact be_order w hu (bmo_live w na au) ha hb
      (aq_comm w ((rpow_step w au lk).mp ax) (cd_axis w hu))
      (aq_comm w bu (cd_axis w hu)) (within_trans w xy yz)
  exact ab

#print axioms bmo_count
#print axioms bmo_pow
#print axioms bmo_mul
#print axioms bmo_mono
#print axioms bmo_live
#print axioms bmo_order
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
