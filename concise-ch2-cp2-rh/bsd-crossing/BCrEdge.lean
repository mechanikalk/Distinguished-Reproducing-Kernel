import BCrSmall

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

/-- The product of the neighbours of d is one less than its square. -/
theorem bcr_neighbors (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hd : rc_count Q e o d)
    (ad : IntrinsicSum Q a e d) (db : IntrinsicSum Q d e b)
    (ab : am_mul Q e o a b x) (dd : am_mul Q e o d d y) :
    IntrinsicSum Q x e y := by
  obtain ⟨z,_,az⟩ := cd_mul w ha hd
  have za := ag_distrib w db az (am_one_right w (cd_axis w ha)) ab
  have zd := ad_right w (an_group w) ad az am_one_left dd
  exact defect_assoc w za ad zd

theorem bcr_twice (w : rw_marked Q e o f M D P)
    (ks : am_mul Q e o k s u) (ss : IntrinsicSum Q s s v)
    (uu : IntrinsicSum Q u u t) : am_mul Q e o k v t := by
  obtain ⟨_,kv,_⟩ := am_total w (ad_axis w ks) v
  exact am_move w kv am_refl am_refl ((an_group w).single (ag_distrib w ss ks ks kv) uu)

/-- A quotient q at spacing i has iq ≤ n. The two adjacent odd
    multipliers a = 2i−1 and b = 2i+1 give ab·(kq²) ≤ 4kn². -/
theorem bcr_edge (w : rw_marked Q e o f M D P)
    (hi : rc_count Q e o i) (ha : rc_count Q e o a)
    (hk : rc_count Q e o k) (hq : rc_count Q e o q) (hn : rc_count Q e o n)
    (ii : IntrinsicSum Q i i d) (ad : IntrinsicSum Q a e d) (db : IntrinsicSum Q d e b)
    (iq : am_mul Q e o i q l) (ln : Within Q e o l n)
    (qq : am_mul Q e o q q r) (kr : am_mul Q e o k r t)
    (nn : am_mul Q e o n n s) (ks : am_mul Q e o k s u)
    (uu : IntrinsicSum Q u u v) (vv : IntrinsicSum Q v v z)
    (bt : am_mul Q e o b t x) (ax : am_mul Q e o a x y) : Within Q e o y z := by
  have hd := count_add w hi hi ii
  have hr := count_mul w hq hq qq
  have ht := count_mul w hk hr kr
  have hl := count_mul w hi hq iq
  obtain ⟨h,_,ab⟩ := cd_mul w ha (rc_succ hd db)
  obtain ⟨m,hm,dd⟩ := cd_mul w hd hd
  obtain ⟨f',_,mt⟩ := cd_mul w hm ht
  have ht' := am_compose w ab bt ax
  have first := be_mono w ht ⟨e,count_one w,bcr_neighbors w ha hd ad db ab dd⟩
    (aq_comm w ht' (cd_axis w ht)) (aq_comm w mt (cd_axis w ht))
  obtain ⟨L',hL,ll⟩ := cd_mul w hl hl
  obtain ⟨I',hI,jj⟩ := cd_mul w hi hi
  have IL := aq_quad w iq iq jj qq ll
  obtain ⟨p,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have hp := rc_succ (count_one w) two
  obtain ⟨b',hb,pp⟩ := cd_mul w hp hp
  have m4 := aq_quad w ((ri_double w two).mpr ii) ((ri_double w two).mpr ii) pp jj dd
  obtain ⟨T',_,bL⟩ := cd_mul w hb hL
  have mr := am_compose w m4 IL bL
  have kT := bhc_assoc w kr (aq_comm w mr (cd_axis w hr)) (aq_comm w mt (cd_axis w ht))
  obtain ⟨v',ss⟩ := (an_group w).reversible.toProbeSum.total s s
  obtain ⟨z',ww⟩ := (an_group w).reversible.toProbeSum.total v' v'
  have Ls := be_both w hl hn ln ll nn
  have bz := am_compose w pp ((ri_double w two).mpr ss) ((ri_double w two).mpr ww)
  exact within_trans w first (be_mono w hk (be_mono w hb Ls bL bz)
    kT (bcr_twice w (bcr_twice w ks ss uu) ww vv))

#print axioms bcr_neighbors
#print axioms bcr_twice
#print axioms bcr_edge
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
