import RHBasisProductOrder
import RHBasisProductSpike
import RHBasisEntry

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

/-- Equality at the upper sum forces both indices to be maximal.
    Their two count deficits are nonnegative and add to zero. -/
theorem basis_product_corner (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (ia : Within Q e o i a) (jb : Within Q e o j b)
    (ij : IntrinsicSum Q i j c) (ab : IntrinsicSum Q a b c) : i = a ∧ j = b := by
  obtain ⟨p,hp,ip⟩ := ia
  obtain ⟨q,hq,jq⟩ := jb
  obtain ⟨d,pq⟩ := (an_group w).reversible.toProbeSum.total p q
  have cd := raq_medial w ip jq ij pq ab
  have eq := (an_group w).cancel cd ((an_group w).reversible.toProbeSum.zero (ra_origin w) c).2 am_refl
  have zeros := ro_proper w (roc_nonnegative w hp) (roc_nonnegative w hq)
    ((ag_rows w am_refl am_refl eq).mp pq)
  exact ⟨pin (rw_exact pin (am_star_axis w (rc_self w ha))) ((rc_add_zero w zeros.1).mp ip),
    pin (rw_exact pin (am_star_axis w (rc_self w hb))) ((rc_add_zero w zeros.2).mp jq)⟩

/-- The top coefficient is the product at the unique contributing pair. -/
theorem basis_product_top (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (left : BandSegment Q e o a a' I H) (right : BandSegment Q e o b b' J G)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) (ab : IntrinsicSum Q a b c)
    (ua : A a u) (vb : B b v) (uv : am_mul Q e o u v y) :
    BasisProduct Q e o H G A B c y := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have ai := (left.2.1 a).mpr ⟨ha,o,rc_null am_refl,(zero a).2⟩
  have bj := (right.2.1 b).mpr ⟨hb,o,rc_null am_refl,(zero b).2⟩
  have corner : ∀ i j, I i → J j → IntrinsicSum Q i j c → i = a ∧ j = b :=
    fun i j hi hj ij => basis_product_corner w pin ha hb ((left.2.1 i).mp hi).2
      ((right.2.1 j).mp hj).2 ij ab
  have outer := basis_sum_spike (A:=fun _ z => z = y) (a:=y) w left.1 ai rfl
  have inner := basis_sum_spike (A:=fun _ z => z = y) (a:=y) w right.1 bj rfl
  unfold BasisProduct
  refine index_map left.1 outer ?_
  intro i t hi row
  rcases row with ⟨ai',ty⟩|⟨ne,to'⟩
  · subst i
    subst t
    refine index_map right.1 inner ?_
    intro j z hj col
    rcases col with ⟨bj',zy⟩|⟨ne,zo⟩
    · subst j
      subst z
      exact .inl ⟨ab,u,v,ua,vb,uv⟩
    exact .inr ⟨fun ij => ne (corner a j ai hj ij).2.symm,zo⟩
  subst t
  refine index_map right.1 (index_zero w right.1) ?_
  intro j z hj zo
  exact .inr ⟨fun ij => ne (corner i j hi hj ij).1.symm,zo⟩

theorem basis_product_beyond (w : rw_marked Q e o f M D P)
    (left : BandSegment Q e o a a' I H) (right : BandSegment Q e o b b' J G)
    (ab : IntrinsicSum Q a b c) (outside : ¬ Within Q e o k c) :
    BasisProduct Q e o H G A B k o := by
  unfold BasisProduct
  refine index_map left.1 (index_zero w left.1) ?_
  intro i t hi eq
  subst t
  refine index_map right.1 (index_zero w right.1) ?_
  intro j z hj zo
  exact .inr ⟨fun ij => outside (basis_product_within w ((left.2.1 i).mp hi).2
    ((right.2.1 j).mp hj).2 ij ab),zo⟩

/-- The product of the recovered bands has degree exactly a + b.
    All higher coefficients vanish in every input enumeration. -/
theorem basis_product_band (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (left : BandSegment Q e o a a' I H) (right : BandSegment Q e o b b' J G)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) (ab : IntrinsicSum Q a b c) :
    let C := BasisProduct Q e o H G (BasisEntry Q e o a) (BasisEntry Q e o b)
    ∃ u v z, BasisEntry Q e o a a u ∧ BasisEntry Q e o b b v ∧
      am_mul Q e o u v z ∧ ¬ SameRow Q z o ∧
      (∀ y, C c y ↔ y = z) ∧ ∀ k y, ¬ Within Q e o k c → (C k y ↔ y = o) := by
  intro C
  have va := basis_column (I:=I) w pin ha (fun i hi => ((left.2.1 i).mp hi).1)
  have vb := basis_column (I:=J) w pin hb (fun j hj => ((right.2.1 j).mp hj).1)
  have vec : BasisVector Q e o (fun _ => True) C := basis_product_vector w pin left.1 right.1 va vb
  obtain ⟨u,ua⟩ := basis_entry_total w pin ha ha
  obtain ⟨v,vb'⟩ := basis_entry_total w pin hb hb
  obtain ⟨z,uv,_⟩ := am_total w (zr_axis w (basis_entry_rational w ha ua)) v
  have top : C c z := basis_product_top w pin left right ha hb ab ua vb' uv
  refine ⟨u,v,z,ua,vb',uv,aq_live w uv (basis_pivot w pin ha ua) (basis_pivot w pin hb vb'),?_,?_⟩
  · intro y
    exact ⟨fun hy => (vec c trivial).2.2 y z hy top,fun eq => eq.symm ▸ top⟩
  intro k y outside
  have tail : C k o := basis_product_beyond w left right ab outside
  exact ⟨fun hy => (vec k trivial).2.2 y o hy tail,fun eq => eq.symm ▸ tail⟩

#print axioms basis_product_corner
#print axioms basis_product_top
#print axioms basis_product_beyond
#print axioms basis_product_band
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
