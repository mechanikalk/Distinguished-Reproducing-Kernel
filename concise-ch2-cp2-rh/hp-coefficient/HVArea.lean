import HVStep

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f i z q u h v g U H V G s t a b : X}

/-- Adding the old position to the changed reading subtracts the
    product of the two old positions from the mixed area. -/
theorem hv_shift_area (w : rw_marked Q e o f M D P)
    (area : Area Q e o U H v g s) (add : IntrinsicSum Q H u a)
    (vu : am_mul Q e o v u b) (sub : IntrinsicSum Q b t s) :
    Area Q e o U a v g t := by
  obtain ⟨_,_,Ug,vH,prev⟩ := area
  obtain ⟨_,va,_⟩ := am_total w (ad_axis w vu) a
  exact ⟨_,_,Ug,va,defect_assoc w (ag_distrib w add vH vu va) sub prev⟩

/-- The ordinary area is the positive endpoint norm. Reversing the
    two columns in the second mixed area makes the two mixed areas
    equal. They lose the same product before each common norm step. -/
theorem hv_area (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (walk : HVWalk Q e o i z q u h v g U H V G) :
    Gaussian Q e o i q ∧ ¬ SameRow Q q o ∧
    Aligned Q e u ∧ Aligned Q e h ∧ Aligned Q e v ∧ Aligned Q e g ∧
    Aligned Q e U ∧ Aligned Q e H ∧ Aligned Q e V ∧ Aligned Q e G ∧
    ∃ m s, NormAt Q e o q m ∧ ro_positive Q e o m ∧ Area Q e o u h v g m ∧
      Area Q e o U H v g s ∧ Area Q e o V G u h s := by
  refine walk (fun q u h v g U H V G =>
    Gaussian Q e o i q ∧ ¬ SameRow Q q o ∧
    Aligned Q e u ∧ Aligned Q e h ∧ Aligned Q e v ∧ Aligned Q e g ∧
    Aligned Q e U ∧ Aligned Q e H ∧ Aligned Q e V ∧ Aligned Q e G ∧
    ∃ m s, NormAt Q e o q m ∧ ro_positive Q e o m ∧ Area Q e o u h v g m ∧
      Area Q e o U H v g s ∧ Area Q e o V G u h s) ?_ ?_
  · have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
    exact ⟨(unit_one w hi).1,am_one_live w,am_unit,am_null w,am_null w,am_unit,
      am_null w,am_null w,am_null w,am_null w,e,o,⟨e,am_star_one,am_one_left⟩,ro_unit w,
      ⟨e,o,am_one_left,am_zero_left,(zero e).1⟩,
      ⟨o,o,am_zero_left,am_zero_left,(zero o).1⟩,
      ⟨o,o,am_zero_left,am_one_left,(zero o).1⟩⟩
  rintro q u h v g U H V G p b n x j y k X₁ J Y T
    ⟨hq,nq,ru,rh,rv,rg,rU,rH,rV,rG,m,s,qm,_,area,left,right⟩ hp pq pn one two
  have hb := gaussian_mul w hi hp.1 hq pq
  have nb := aq_live w pq hp.2.1 nq
  obtain ⟨d,bd,_⟩ := gaussian_norm w hi hb
  have nm := norm_mul w pn qm pq bd
  obtain ⟨rx,rj,rX,rJ⟩ := hv_axes w ru rh rU rH one
  obtain ⟨ry,rk,rY,rT⟩ := hv_axes w rv rg rV rG two
  obtain ⟨base,a,Hu,step⟩ := one
  obtain ⟨other,c,Gv,next⟩ := two
  obtain ⟨r,uv,_⟩ := am_total w ru v
  obtain ⟨t,sub⟩ := (an_group w).reversible.onto r s
  obtain ⟨l,nt,_⟩ := am_total w (ad_axis w nm) t
  exact ⟨hb,nb,rx,rj,ry,rk,rX,rJ,rY,rT,d,l,bd,
    ⟨ro_diag w (norm_pair_axis w bd),fun no => nb ((norm_zero w bd).mp no)⟩,
    area_step w ru rh rv rg base other area nm,
    area_step w rU (an_sum_axis w rH ru Hu) rv rg step other
      (hv_shift_area w left Hu (aq_comm w uv rv) sub) nt,
    area_step w rV (an_sum_axis w rG rv Gv) ru rh next base
      (hv_shift_area w right Gv uv sub) nt⟩

#print axioms hv_shift_area
#print axioms hv_area
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
