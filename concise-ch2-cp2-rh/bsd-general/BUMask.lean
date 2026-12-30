import BOReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f A B : X}

/-- Compute 6(4A³ + 27B²)² by squaring the signed sum, then
    multiplying by three and by two. The zero value is allowed. -/
def BUMask (Q : X → X → Prop) (e o A B h : X) : Prop :=
  ∃ n q j k c b g y u l r, IntrinsicSum Q e e n ∧ IntrinsicSum Q e n q ∧
    am_mul Q e o n n j ∧ hs_cube Q e o q k ∧ hs_cube Q e o A c ∧
    am_mul Q e o B B b ∧ am_mul Q e o j c g ∧ am_mul Q e o k b y ∧
    IntrinsicSum Q g y u ∧ am_mul Q e o u u l ∧ am_mul Q e o q l r ∧
    am_mul Q e o n r h

theorem bu_mask (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) :
    (∃ h, BUMask Q e o A B h) ∧ ∀ h, BUMask Q e o A B h →
      rc_count Q e o h ∧ (∃ n, IntrinsicSum Q e e n ∧ CountPrime Q e o n ∧
        CountDvd Q e o n h) ∧ ∀ t, BUMask Q e o A B t → SameRow Q h t := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨n,two⟩ := plus e e
  obtain ⟨q,en⟩ := plus e n
  have one := count_one w
  have zero := (grp.reversible.toProbeSum.zero (ra_origin w) e).1
  have prime : CountPrime Q e o n :=
    ⟨rc_succ one two,ri_two_live w two,fun ne => am_one_live w (rc_injective w two zero ne),
      fun _ _ hx hy => factor_two w hx hy two⟩
  have hq := count_add w one prime.1 en
  obtain ⟨j,hj,nn⟩ := cd_mul w prime.1 prime.1
  obtain ⟨i,hi,qq⟩ := cd_mul w hq hq
  obtain ⟨k,hk,qi⟩ := cd_mul w hq hi
  obtain ⟨c,cube,_⟩ := denominator_cube w (am_star_axis w (whole_real w hA))
  obtain ⟨b,bb,_⟩ := am_total w (am_star_axis w (whole_real w hB)) B
  obtain ⟨g,jc,_⟩ := am_total w (cd_axis w hj) c
  obtain ⟨y,hy,kb⟩ := cd_mul w hk (whole_square w hB bb)
  obtain ⟨u,gy⟩ := plus g y
  have hg := whole_mul w (.inl hj) (bp_whole_cube w hA cube) jc
  have hu := whole_add w hg (.inl hy) gy
  obtain ⟨l,uu,_⟩ := am_total w (am_star_axis w (whole_real w hu)) u
  obtain ⟨r,hr,ql⟩ := cd_mul w hq (whole_square w hu uu)
  obtain ⟨h,hh,nr⟩ := cd_mul w prime.1 hr
  refine ⟨⟨h,n,q,j,k,c,b,g,y,u,l,r,two,en,nn,⟨i,qq,qi⟩,cube,bb,jc,kb,gy,uu,ql,nr⟩,?_⟩
  obtain ⟨d,aa,ad⟩ := cube
  have unique : ∀ t, BUMask Q e o A B t → SameRow Q h t := by
    rintro t ⟨_,_,_,_,_,_,_,_,_,_,_,two',en',nn',⟨_,qq',qi'⟩,⟨_,aa',ad'⟩,
      bb',jc',kb',gy',uu',ql',nr'⟩
    have N := grp.single two two'
    have Q' := grp.single ((ag_rows w am_refl N am_refl).mp en) en'
    have J := am_congr w nn nn' N N
    have K := am_congr w qi qi' Q' (am_congr w qq qq' Q' Q')
    have C := am_congr w ad ad' am_refl (am_congr w aa aa' am_refl am_refl)
    have G := am_congr w jc jc' J C
    have Y := am_congr w kb kb' K (am_congr w bb bb' am_refl am_refl)
    have U := grp.single ((ag_rows w G Y am_refl).mp gy) gy'
    exact am_congr w nr nr' N (am_congr w ql ql' Q' (am_congr w uu uu' U U))
  intro t mask
  have ht := unique t mask
  exact ⟨count_move w hh ht,⟨n,two,prime,r,hr,am_move w nr am_refl am_refl ht⟩,
    fun s other => am_trans (am_rev ht) (unique s other)⟩

#print axioms BUMask
#print axioms bu_mask
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
