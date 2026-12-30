import RHBasisProductTop
import RHBasisRemainder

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
variable {a' b' c' : X}
variable {A B U V : X → X → Prop} {I J N : X → Prop}
variable {F G H : (X → X → Prop) → X → Prop}

/-- The top row of a combination is a single product, in any enumeration. -/
theorem basis_product_pivot (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (target : BandSegment Q e o c c' N F) (hc : rc_count Q e o c)
    (vec : BasisVector Q e o N A) (weight : A c t) (pivot : BasisEntry Q e o c c d)
    (read : BasisRead Q e o F A c y) : am_mul Q e o t d y := by
  have here := (target.2.1 c).mpr
    ⟨hc,o,rc_null am_refl,((an_group w).reversible.toProbeSum.zero (ra_origin w) c).2⟩
  obtain ⟨z,td,_⟩ := am_total w (zr_axis w ((vec c here).2.1 t weight)) d
  have top : BasisRead Q e o F A c z := by
    have spike := basis_sum_spike (A:=fun _ r => r = z) (a:=z) w target.1 here rfl
    refine index_map target.1 spike ?_
    intro i r hi cell
    rcases cell with ⟨ci,rz⟩|⟨ne,ro⟩
    · subst i
      subst r
      exact ⟨t,d,weight,pivot,td⟩
    subst r
    obtain ⟨ct,ic⟩ := (target.2.1 i).mp hi
    obtain ⟨u,iu⟩ := (vec i hi).1
    obtain ⟨v,iv⟩ := basis_entry_total w pin ct hc
    have vo := basis_above w pin ct (fun ci => ne (within_antisymm w pin hc ci ic)) iv
    exact ⟨u,v,iu,iv,am_move w (am_zero_right w (zr_axis w ((vec i hi).2.1 u iu)))
      am_refl (am_rev vo) am_refl⟩
  have idx := fun i hi => ((target.2.1 i).mp hi).1
  exact am_move w td am_refl am_refl (basis_read_unique w pin target.1 idx vec top read)

/-- The highest band actually occurs. Its weight is the product of the
    two leading coefficients divided by the output pivot. -/
theorem basis_product_leading (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (left : BandSegment Q e o a a' I H) (right : BandSegment Q e o b b' J G)
    (target : BandSegment Q e o c c' N F)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) (ab : IntrinsicSum Q a b c)
    (exp : BasisExpansion Q e o N F
      (BasisProduct Q e o H G (BasisEntry Q e o a) (BasisEntry Q e o b)) A) :
    ∃ u v z d t, BasisEntry Q e o a a u ∧ BasisEntry Q e o b b v ∧
      BasisEntry Q e o c c d ∧ am_mul Q e o u v z ∧ am_mul Q e o t d z ∧
      A c t ∧ ¬ SameRow Q t o := by
  have hc := count_add w ha hb ab
  have here := (target.2.1 c).mpr
    ⟨hc,o,rc_null am_refl,((an_group w).reversible.toProbeSum.zero (ra_origin w) c).2⟩
  obtain ⟨u,v,z,ua,vb,uv,nz,top,_⟩ := basis_product_band w pin left right ha hb ab
  obtain ⟨d,pivot⟩ := basis_entry_total w pin hc hc
  obtain ⟨t,weight⟩ := (exp.1 c here).1
  have read := exp.2 c here z ((top z).mpr rfl)
  have td := basis_product_pivot w pin target hc exp.1 weight pivot read
  exact ⟨u,v,z,d,t,ua,vb,pivot,uv,td,weight,fun to' => nz ((am_zero w td).mpr (.inl to'))⟩

#print axioms basis_product_pivot
#print axioms basis_product_leading
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
