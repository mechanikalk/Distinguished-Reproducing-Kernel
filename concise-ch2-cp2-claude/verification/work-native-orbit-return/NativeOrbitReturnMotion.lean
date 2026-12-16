import NativeOrbitReturnPropagation

/-! A paired motion detected anywhere forces the origin from the two orbit tests, a swap image, and one pencil comparison. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times Corner Grid)
open PencilMoves (zero_axis)

variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i x y q s t u v a b r z w k n j l d : X}
variable {M N D T S : X → X → Prop}

theorem orbit_moves_unit (r : AxisCover K e o) (a : Orient K e)
    (m : PairedMotion K) (ho : RowStill K o) : ¬ RowStill K e := by
  intro he
  apply m
  intro x
  exact (orbit_two r a (RowStill K) (fun _ d _ _ => rows_move d)
    (fun _ _ => pair_rows) x).elim (fun h => h.mpr ho) (fun h => h.mpr he)

theorem orbit_only_still (r : AxisCover K e o) (ne : ¬ RowStill K e)
    (h : RowStill K x) : x=o := by
  have v : Radial (Links K) e x := .inr (by
    rintro ⟨y,p,q⟩
    exact ne (row_partner_contact (row_partner_contact h q) (links_swap p)))
  exact (r x ⟨_,v,fun _ => Iff.rfl⟩).resolve_right (fun p => ne ((pair_rows p).mpr h))

theorem orbit_motion_origin (r : AxisCover K e o) (a : Orient K e) (m : PairedMotion K)
    (ex : LabelOrbit K e f) (lo : Same (Links K) f o e) : Origin (Links K) o := by
  intro y hit
  have tag : ∃ u v, ConstantRow K u v :=
    hit.elim (fun ⟨_,_,_,h⟩ => ⟨_,_,h⟩) (fun ⟨_,_,_,h⟩ => ⟨_,_,h⟩)
  obtain ⟨_,_,t⟩ := tag
  have ho := orbit_static r a (motion_breaks_all m) t
  have ne := orbit_moves_unit r a m ho
  obtain ⟨_,d,ef⟩ := ex
  have nf : ¬ RowStill K f := fun h => ne (still_move d ef h)
  have rf : Radial (Links K) f o := .inr (by
    rintro ⟨z,p,q⟩
    exact nf (row_partner_contact (row_partner_contact ho q) (links_swap p)))
  have self : Links K o o := orbit_only_still r ne (row_partner_contact ho hit) ▸ hit
  exact ne (row_partner_contact ho (links_swap ((lo o rf).mp self)))

theorem orbit_motion_still (r : AxisCover K e o) (a : Orient K e) (m : PairedMotion K)
    (ex : LabelOrbit K e f) (lo : Same (Links K) f o e) (x : X) :
    RowStill K x ↔ x=o := by
  have z := orbit_motion_origin r a m ex lo
  have h : RowStill K o := fun _ p t =>
    ⟨fun h => (z t h).elim,fun h => by
      obtain ⟨_,_,b,w⟩ := p
      exact ((b.zero w).mp z t h).elim⟩
  exact ⟨orbit_only_still r (orbit_moves_unit r a m h),fun eq => eq.symm ▸ h⟩

theorem orbit_motion_centre (r : AxisCover K e o) (a : Orient K e) (m : PairedMotion K)
    (ex : LabelOrbit K e f) (lo : Same (Links K) f o e) : TableCentre K o := by
  intro D d
  obtain ⟨x,h⟩ := d.1 o
  have t := orbit_motion_still r a m ex lo
  exact (t x).mp ((rows_move d h).mp ((t o).mpr rfl)) ▸ h

#print axioms orbit_moves_unit
#print axioms orbit_only_still
#print axioms orbit_motion_origin
#print axioms orbit_motion_still
#print axioms orbit_motion_centre
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
