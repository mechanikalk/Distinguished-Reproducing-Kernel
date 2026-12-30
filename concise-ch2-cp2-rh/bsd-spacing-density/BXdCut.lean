import BXdUpper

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

/-- Remove the contribution of the unit after applying the common
    survivor count. The remaining radius l need only cover t(r+i)-mr. -/
theorem bxd_cut (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (hm : rc_count Q e o m) (hr : rc_count Q e o r)
    (hi : rc_count Q e o i) (hl : rc_count Q e o l) (ha : rc_count Q e o a)
    (ratio : ∀ x y z u v, am_mul Q e o t r x → am_mul Q e o t i y →
      am_mul Q e o m r z → IntrinsicSum Q x y u → IntrinsicSum Q z l v → Within Q e o u v)
    (ra : am_mul Q e o r a b) (ia : am_mul Q e o i a j)
    (tb : am_mul Q e o t b p) (tj : am_mul Q e o t j q) (pq : IntrinsicSum Q p q J)
    (pu : IntrinsicSum Q p u v) (lim : Within Q e o v E)
    (mE : am_mul Q e o m E x) (tJ : am_mul Q e o t J y) (xy : Within Q e o x y)
    (mu : am_mul Q e o m u z) (tl : am_mul Q e o t l h)
    (ha' : am_mul Q e o h a s) : Within Q e o z s := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨x₁,hx,tr⟩ := cd_mul w ht hr
  obtain ⟨y₁,hy,ti⟩ := cd_mul w ht hi
  obtain ⟨z₁,hz,mr⟩ := cd_mul w hm hr
  obtain ⟨U,x₁y₁⟩ := plus x₁ y₁
  obtain ⟨V,z₁l⟩ := plus z₁ l
  obtain ⟨d,hd,za⟩ := cd_mul w hz ha
  obtain ⟨c,hc,la⟩ := cd_mul w hl ha
  obtain ⟨D',dc⟩ := plus d c
  obtain ⟨A,_,Ua⟩ := cd_mul w ha (count_add w hx hy x₁y₁)
  obtain ⟨B,_,Va⟩ := cd_mul w ha (count_add w hz hl z₁l)
  have AJ := grp.single (ad_right w grp x₁y₁ (am_compose w tr ra tb)
    (am_compose w ti ia tj) (aq_comm w Ua (cd_axis w (count_add w hx hy x₁y₁)))) pq
  have BD := grp.single (ad_right w grp z₁l za la (aq_comm w Va (cd_axis w (count_add w hz hl z₁l)))) dc
  have step := be_mono w ha (ratio x₁ y₁ z₁ U V tr ti mr x₁y₁ z₁l)
    (am_move w Ua am_refl am_refl AJ) (am_move w Va am_refl am_refl BD)
  obtain ⟨W,tD,_⟩ := am_total w (cd_axis w ht) D'
  obtain ⟨N,mv,_⟩ := am_total w (cd_axis w hm) v
  obtain ⟨R,mp,_⟩ := am_total w (cd_axis w hm) p
  have td := packet_commute w (bhc_assoc w mr ra za) tb mp
  exact bpg_cancel w (ag_distrib w pu mp mu mv) (ag_distrib w dc td (bhc_assoc w tl la ha') tD)
    (within_trans w (be_mono w hm lim mv mE) (within_trans w xy (be_mono w ht step tJ tD)))

#print axioms bxd_cut
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
