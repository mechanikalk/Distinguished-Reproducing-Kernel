import RHBandGridCount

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

variable {I : X → Prop} {H : (X → X → Prop) → X → Prop}

/-- The k+1 reading at the actual label of the cell (r,s). -/
def BandDimension (Q : X → X → Prop) (e o l r s x : X) :=
  ∃ u v a k, BandCell Q e o l r s u v ∧ BandLabel Q r v a k ∧ IntrinsicSum Q k e x

theorem band_dimension_total (w : rw_marked Q e o f M D P)
    (seg : BandSegment Q e o l n I H) (hr : I r) (hs : I s) :
    ∃ x, BandDimension Q e o l r s x := by
  obtain ⟨cr,rl⟩ := (seg.2.1 r).mp hr
  obtain ⟨cs,sl⟩ := (seg.2.1 s).mp hs
  obtain ⟨u,v,cell⟩ := band_cell_iff.mpr ⟨cr,cs,rl,sl⟩
  obtain ⟨a,k,_,lab,_⟩ := band_label_total w r v
  obtain ⟨x,ke⟩ := (an_group w).reversible.toProbeSum.total k e
  exact ⟨x,u,v,a,k,cell,lab,ke⟩

/-- Transposing the pair (r,s) exchanges k+1 with its complement
    in 2(l+1). This cancellation also holds on the diagonal. -/
theorem band_dimension_pair (w : rw_marked Q e o f M D P)
    (le : IntrinsicSum Q l e n) (nn : IntrinsicSum Q n n d)
    (first : BandDimension Q e o l r s x) (second : BandDimension Q e o l s r y) :
    IntrinsicSum Q x y d := by
  obtain ⟨_,_,_,_,⟨_,_,_,_,_,sv⟩,⟨_,_,_,rv⟩,ke⟩ := first
  obtain ⟨_,_,_,_,⟨_,_,_,_,_,ru⟩,⟨_,_,_,su⟩,je⟩ := second
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨_,ll⟩ := add l l
  obtain ⟨_,ee⟩ := add e e
  have kj := raq_medial w ru (an_swap w sv) rv (an_swap w su) ll
  exact raq_medial w kj ee ke je (raq_medial w le le ll ee nn)

/-- Add the transpose of a square array to itself. A constant pair
    total determines twice the sum of the entire array. -/
theorem band_fold_pair (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (sum : IndexSum Q o I H) {U : X → X → X → Prop} (rd : Aligned Q e d)
    (rows : H (fun i => H (U i)) z) (zz : IntrinsicSum Q z z t)
    (pair : ∀ i j a b, U i j a → U j i b → IntrinsicSum Q a b d) :
    H (fun _ => H (fun _ x => x = d)) t := by
  have cols := (index_exchange (U:=U) w pin sum sum).mp rows
  refine index_map sum (index_add w pin sum rows cols zz) ?_
  rintro i _ _ ⟨_,_,left,right,ab⟩
  refine index_map sum (index_add w pin sum left right ab) ?_
  rintro j _ _ ⟨a,b,ia,jb,xy⟩
  exact pin (rw_exact pin rd) ((an_group w).single xy (pair i j a b ia jb))

theorem band_dimension_sum (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (seg : BandSegment Q e o l n I H) (le : IntrinsicSum Q l e n)
    (nn : am_mul Q e o n n d) (dn : am_mul Q e o d n t)
    (total : H (fun i => H (BandDimension Q e o l i)) z) : z = t := by
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨p,np⟩ := add n n
  obtain ⟨a,zz⟩ := add z z
  obtain ⟨b,tt⟩ := add t t
  have rn := ad_axis w nn
  have rp := an_sum_axis w rn rn np
  have twice := band_fold_pair (U:=BandDimension Q e o l) w pin seg.1 rp total zz
    (fun _ _ _ _ => band_dimension_pair w le np)
  have const := (band_counts w pin seg nn dn).2
  have flat := band_fold_pair (U:=fun _ _ x => x = n) w pin seg.1 rp const tt
    (by intro i j x y h k; subst x; subst y; exact np)
  have ab : SameRow Q a b := by
    refine index_single w seg.1 ?_ twice flat
    intro i x y _ hx hy
    refine index_single w seg.1 ?_ hx hy
    intro j u v _ hu hv
    subst u
    subst v
    exact am_refl
  exact pin (rw_exact pin (am_closed w dn rn)) (ri_half_unique w zz tt ab)

def GridSizeLaws (Q : X → X → Prop) (e o : X) :=
  ∀ l, rc_count Q e o l →
    ∃ n d t I H, IntrinsicSum Q l e n ∧ am_mul Q e o n n d ∧ am_mul Q e o d n t ∧
      BandSegment Q e o l n I H ∧ H (fun _ => H (fun _ x => x = e)) d ∧
      H (fun r => H (BandDimension Q e o l r)) t ∧
      ∀ z, H (fun r => H (BandDimension Q e o l r)) z → z = t

/-- The same explicit enumeration has (l+1)^2 cells and total k+1
    equal to (l+1)^3. The carrier counts are internal. -/
theorem grid_size_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e) :
    GridSizeLaws Q e o := by
  intro l hl
  obtain ⟨n,le⟩ := (an_group w).reversible.toProbeSum.total l e
  have rn := am_star_axis w (rc_self w (rc_succ hl le))
  obtain ⟨d,nn,_⟩ := am_total w rn n
  obtain ⟨t,dn,_⟩ := am_total w (am_closed w nn rn) n
  obtain ⟨I,H,seg⟩ := band_segment w pin hl le
  have all : ∃ z, H (fun i => H (BandDimension Q e o l i)) z :=
    index_total w seg.1 (fun i hi => index_total w seg.1 (fun j hj => band_dimension_total w seg hi hj))
  obtain ⟨z,rows⟩ := all
  have eq := band_dimension_sum w pin seg le nn dn rows
  exact ⟨n,d,t,I,H,le,nn,dn,seg,(band_counts w pin seg nn dn).1,eq ▸ rows,
    fun _ => band_dimension_sum w pin seg le nn dn⟩

#print axioms BandDimension
#print axioms band_dimension_total
#print axioms band_dimension_pair
#print axioms band_fold_pair
#print axioms band_dimension_sum
#print axioms GridSizeLaws
#print axioms grid_size_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
