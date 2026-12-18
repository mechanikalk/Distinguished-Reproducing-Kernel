import RHPairTrace

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f n m a b c d k t x y z u v : X}

/-- The change in the product under a common shift z is z(n + m + z). -/
theorem trace_expand (w : rw_marked Q e o f M D P) (rz : Aligned Q e z)
    (prod : am_mul Q e o n m c) (nx : IntrinsicSum Q n z x) (my : IntrinsicSum Q m z y)
    (xy : am_mul Q e o x y d) (nm : IntrinsicSum Q n m k) (kt : IntrinsicSum Q k z t) :
    ∃ l, am_mul Q e o z t l ∧ IntrinsicSum Q c l d := by
  obtain ⟨_,zn,_⟩ := am_total w rz n
  obtain ⟨_,zy,_⟩ := am_total w rz y
  obtain ⟨l,zt,_⟩ := am_total w rz t
  obtain ⟨_,ny,_⟩ := am_total w (ad_axis w prod) y
  have first := ag_distrib w my prod (aq_comm w zn (ad_axis w prod)) ny
  have second := ag_distrib w (az_rotate w nm my kt) zn zy zt
  exact ⟨l,zt,az_rotate w first second (ad_right w (an_group w) nx ny zy xy)⟩

/-- With the product known, one nonzero shift recovers the sum
    and hence the unordered pair. The two entries may coincide. -/
theorem trace_recover_product (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (rn : Aligned Q e n) (rm : Aligned Q e m) (ra : Aligned Q e a) (rb : Aligned Q e b)
    (rz : Aligned Q e z) (nz : ¬ SameRow Q z o)
    (prod : am_mul Q e o n m c) (other : am_mul Q e o a b c)
    (hz : PairTrace Q e o n m z v) (kz : PairTrace Q e o a b z v) :
    (n=a ∧ m=b) ∨ (n=b ∧ m=a) := by
  have group := an_group w
  have plus := group.reversible.toProbeSum.total
  obtain ⟨x,rx,nx,_⟩ := ah_sum w rn rz
  obtain ⟨y,my⟩ := plus m z
  obtain ⟨_,ap⟩ := plus a z
  obtain ⟨_,bq⟩ := plus b z
  obtain ⟨_,xy,_⟩ := am_total w rx y
  have pq := trace_products w hz kz nx my ap bq xy
  obtain ⟨k,rk,nm,_⟩ := ah_sum w rn rm
  obtain ⟨l,ab⟩ := plus a b
  obtain ⟨_,kt⟩ := plus k z
  obtain ⟨_,ls⟩ := plus l z
  obtain ⟨_,zt,left⟩ := trace_expand w rz prod nx my xy nm kt
  obtain ⟨_,zs,right⟩ := trace_expand w rz other ap bq pq ab ls
  have ts := (am_cancel w nz zt zs).mpr (group.cancel left right am_refl)
  have kl := group.cancel (an_swap w kt) (an_swap w ls) ts
  have abk := (ag_rows w am_refl am_refl (am_rev kl)).mp ab
  rcases sum_product_fibre w pin rk nm abk prod (aq_comm w other rb) with na|nb
  · subst a
    exact .inl ⟨rfl,pin (rw_exact pin rb) (group.cancel nm abk am_refl)⟩
  subst b
  exact .inr ⟨rfl,pin (rw_exact pin ra) (group.cancel nm (an_swap w abk) am_refl)⟩

/-- The zero sample supplies the product. One additional sample at
    any nonzero scalar then distinguishes all unordered pairs. -/
theorem trace_recover (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (rn : Aligned Q e n) (rm : Aligned Q e m) (ra : Aligned Q e a) (rb : Aligned Q e b)
    (rz : Aligned Q e z) (nz : ¬ SameRow Q z o)
    (h0 : PairTrace Q e o n m o u) (k0 : PairTrace Q e o a b o u)
    (hz : PairTrace Q e o n m z v) (kz : PairTrace Q e o a b z v) :
    (n=a ∧ m=b) ∨ (n=b ∧ m=a) := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨_,prod,_⟩ := am_total w rn m
  have other := trace_products w h0 k0
    (zero n).2 (zero m).2 (zero a).2 (zero b).2 prod
  exact trace_recover_product w pin rn rm ra rb rz nz prod other hz kz

#print axioms trace_expand
#print axioms trace_recover_product
#print axioms trace_recover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
