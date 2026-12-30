import RHScalarNorm

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d h i j m n p q t u v x : X}

/-- The same compact measurement is obtained at both probes. -/
def EqualDistances (Q : X → X → Prop) (e o : X) (x p q : X) : Prop :=
  ∃ d, RadialGram Q e o true x p d ∧ RadialGram Q e o true x q d

/-- For opposite unit turns the two cross terms are negatives.
    Equal norms of the differences force each cross term to vanish. -/
theorem mirror_unit (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (ij : am_star Q e o i j) (ra : Aligned Q e a)
    (iu : IntrinsicSum Q i u a) (jv : IntrinsicSum Q j v a)
    (ud : NormAt Q e o u d) (vh : NormAt Q e o v h) :
    SameRow Q d h ↔ am_star Q e o a a := by
  have g := an_group w
  have total := g.reversible.toProbeSum.total
  have zero := g.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨neg,inv⟩ := turn_star w hi ij
  have ri := am_star_axis w ij
  have rj := am_star_axis w (am_star_rev w ij)
  have live : ¬ SameRow Q i o := fun z => am_one_live w ((am_zero w inv).mpr (.inl z))
  have ie : NormAt Q e o i e := ⟨j,ij,inv⟩
  have je : NormAt Q e o j e := ⟨i,am_star_rev w ij,am_reverse w inv⟩
  obtain ⟨b,_,ab,ba,_⟩ := am_star_total w ra
  obtain ⟨k,ia,_⟩ := am_total w ri a
  obtain ⟨l,ja,_⟩ := am_total w rj a
  obtain ⟨r,ib,_⟩ := am_total w ri b
  obtain ⟨s,jb,_⟩ := am_total w rj b
  obtain ⟨y,lr⟩ := total l r
  obtain ⟨z,ks⟩ := total k s
  have kl := ad_right w g neg ia ja am_zero_left
  have rs := ad_right w g neg ib jb am_zero_left
  have yz := raq_medial w (an_swap w kl) rs lr ks (zero o).1
  obtain ⟨n,aa,_⟩ := ap_total w a a
  obtain ⟨_,ne⟩ := total n e
  have left := plane_gap w aa (norm_pair_axis w ie) iu (norm_pair_axis w ud)
    (hs_pair_product w (am_star_rev w ij) (aq_comm w ja ra)) (hs_pair_product w ba ib) ne lr
  have right := plane_gap w aa (norm_pair_axis w je) jv (norm_pair_axis w vh)
    (hs_pair_product w ij (aq_comm w ia ra)) (hs_pair_product w ba jb) ne ks
  constructor
  · intro dh
    have same := g.cancel (an_swap w ((ag_rows w am_refl dh am_refl).mp left))
      (an_swap w right) am_refl
    have yy := (ag_rows w am_refl (am_rev same) am_refl).mp yz
    have yo := ri_half_unique w yy (zero o).1 am_refl
    have rk := an_unique w ((ag_rows w am_refl am_refl yo).mp lr) (an_swap w kl)
    exact am_star_move w ab am_refl ((am_cancel w live ib ia).mpr rk)
  intro self
  have rk := (am_cancel w live ib ia).mp (am_star_congr w ab self am_refl)
  have yo := g.single ((ag_rows w am_refl rk am_refl).mp lr) (an_swap w kl)
  have zo := g.cancel ((ag_rows w yo am_refl am_refl).mp yz) (zero o).1 am_refl
  exact g.cancel ((ag_rows w (am_trans yo (am_rev zo)) am_refl am_refl).mp left) right am_refl

/-- Scaling both marks by c multiplies the compact distance reading
    by the norm of c, even when c is zero. -/
theorem mirror_scaled (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (cn : NormAt Q e o c n) (ra : Aligned Q e a) (ri : Aligned Q e i)
    (ca : am_mul Q e o c a x) (ci : am_mul Q e o c i p)
    (iu : IntrinsicSum Q i u a) (ud : NormAt Q e o u d) :
    RadialGram Q e o true x p t ↔ am_mul Q e o n d t := by
  obtain ⟨_,xn⟩ := scalar_norm w (am_closed w ca ra)
  obtain ⟨_,pn⟩ := scalar_norm w (am_closed w ci ri)
  obtain ⟨_,cu,_⟩ := am_total w (ad_axis w ca) u
  obtain ⟨_,vu⟩ := scalar_norm w (am_closed w cu (az_diff_axis w ri ra iu))
  have nd := norm_mul w cn ud cu vu
  apply (compact_axis w pin xn pn (ag_distrib w iu ci cu ca) vu).trans
  constructor
  · rintro rfl
    exact nd
  exact fun nt => pin (rw_exact pin (norm_pair_axis w vu).1) (am_congr w nt nd am_refl am_refl)

/-- The bisector of the two opposite quarter-turns of c is exactly
    the real scalar multiples of c. Only the reference must be nonzero. -/
theorem mirror_distance (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (ij : am_star Q e o i j) (live : ¬ SameRow Q c o)
    (ra : Aligned Q e a) (ca : am_mul Q e o c a x)
    (ci : am_mul Q e o c i p) (cj : am_mul Q e o c j q) :
    EqualDistances Q e o x p q ↔ am_star Q e o a a := by
  have onto := (an_group w).reversible.onto
  have ri := am_star_axis w ij
  have rj := am_star_axis w (am_star_rev w ij)
  obtain ⟨u,iu⟩ := onto i a
  obtain ⟨v,jv⟩ := onto j a
  obtain ⟨d,ud⟩ := scalar_norm w (az_diff_axis w ri ra iu)
  obtain ⟨h,vh⟩ := scalar_norm w (az_diff_axis w rj ra jv)
  obtain ⟨n,cn⟩ := scalar_norm w (ad_axis w ca)
  have nn : ¬ SameRow Q n o := fun z => live ((norm_zero w cn).mp z)
  apply Iff.trans _ (mirror_unit w hi ij ra iu jv ud vh)
  constructor
  · rintro ⟨_,left,right⟩
    exact (am_cancel w nn ((mirror_scaled w pin cn ra ri ca ci iu ud).mp left)
      ((mirror_scaled w pin cn ra rj ca cj jv vh).mp right)).mpr am_refl
  intro dh
  obtain ⟨t,nt,_⟩ := am_total w (norm_pair_axis w cn).1 d
  exact ⟨t,(mirror_scaled w pin cn ra ri ca ci iu ud).mpr nt,
    (mirror_scaled w pin cn ra rj ca cj jv vh).mpr (am_move w nt am_refl dh am_refl)⟩

#print axioms EqualDistances
#print axioms mirror_unit
#print axioms mirror_scaled
#print axioms mirror_distance
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
