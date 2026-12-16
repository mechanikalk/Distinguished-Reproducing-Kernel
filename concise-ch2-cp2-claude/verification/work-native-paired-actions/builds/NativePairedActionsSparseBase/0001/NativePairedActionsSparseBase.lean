import NativePairedActionsAlternative
import NativePairedActionsScan

/-! Delete all entries in the origin column except the entry at the
origin itself. Every constant row and every incidence survives. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
open Seed Generation
open NativeIncidencePlane (Origin Radial)
open PencilMoves (zero_axis)
variable {X : Type} {K : X → X → X → Prop} {e f o x y u v z : X}
variable {M N S : X → X → Prop}

def Sparse (K : X → X → X → Prop) (o x y z : X) := K x y z ∧ (x=o ∨ y≠o)

variable (d : Datum K e f o)
include d

theorem sparse_gap : ∀ z, ¬ Sparse K o e o z :=
  fun _ h => h.2.elim (fun eq => d.spine.unit (eq.symm ▸ d.spine.origin)) (fun n => n rfl)

theorem sparse_row : ConstantRow (Sparse K o) o e :=
  fun y => ⟨d.2.origin_row d.spine y,.inl rfl⟩

theorem sparse_rows (x z : X) : ConstantRow K x z ↔ ConstantRow (Sparse K o) x z := by
  refine ⟨fun row y => ⟨row y,.inl ?_⟩,fun r y => (r y).1⟩
  exact d.spine.pin (((pencil_data_iff.mpr d).constant).mp row).1

theorem sparse_edges : Equivalent (KernelEdges K) (KernelEdges (Sparse K o)) := by
  intro x y
  constructor
  · intro hit
    have ne : y≠o := fun eq => d.spine.origin x (eq ▸ d.spine.symmetric hit)
    obtain ⟨z,w,k,r⟩ := hit
    exact ⟨z,w,⟨k,.inr ne⟩,(sparse_rows d z w).mp r⟩
  · rintro ⟨z,w,k,r⟩
    exact ⟨z,w,k.1,(sparse_rows d z w).mpr r⟩

theorem sparse_pin (x : X) : Origin (KernelEdges K) x ↔ x=o :=
  ⟨d.spine.pin,fun eq => eq.symm ▸ d.spine.origin⟩

theorem sparse_column (x z : X) : K x o z ↔ K o e z := by
  have p := d.spine
  obtain ⟨_,_,gx⟩ := p.cover x
  have ro : Radial (KernelEdges K) e o := zero_axis p.origin
  have j := adjoint_zero p
  have g := pair_grid p gx (p.row_zero ro) j j
    (p.times_zero_right gx.1) (p.times_zero_right gx.2.1)
    ((Seed.moves p.incidence p.moves).plus_zero ro p.origin)
  exact project_label p (pencil_data_iff.mpr d).2.1 g

theorem sparse_restore (col : y=o ↔ v=o) (label : Sparse K o x y z ↔ Sparse K o u v z) :
    K x y z ↔ K u v z := by
  obtain ⟨_,_,b,h,r⟩ := d.spine.orbits.transitive y
  rcases d.spine.split r with zero|nz
  · have yes := (sparse_pin d y).mp ((b.origin h).mpr zero)
    have yes' := col.mp yes
    subst y v
    exact (sparse_column d x z).trans (sparse_column d u z).symm
  · have ne : y≠o := fun eq => nz ((b.origin h).mp ((sparse_pin d y).mpr eq))
    exact ⟨fun k => (label.mp ⟨k,.inr ne⟩).1,
      fun k => (label.mpr ⟨k,.inr (fun eq => ne (col.mpr eq))⟩).1⟩

theorem sparse_transports (S : X → X → Prop) : Transport K S ↔ Transport (Sparse K o) S := by
  constructor
  · intro t
    have pin {x u} (sx : S x u) : x=o ↔ u=o :=
      (sparse_pin d x).symm.trans ((t.bridge.origin sx).trans (sparse_pin d u))
    exact ⟨t.1,t.2.1,fun sx sy z =>
      and_congr (t.2.2 sx sy z) (or_congr (pin sx) (not_congr (pin sy)))⟩
  · intro t
    have pin (x) := ((sparse_edges d).origin x).symm.trans (sparse_pin d x)
    exact ⟨t.1,t.2.1,fun sx sy z => sparse_restore d
      ((pin _).symm.trans ((t.bridge.origin sy).trans (pin _))) (t.2.2 sx sy z)⟩

#print axioms Sparse
#print axioms sparse_gap
#print axioms sparse_row
#print axioms sparse_rows
#print axioms sparse_edges
#print axioms sparse_pin
#print axioms sparse_column
#print axioms sparse_restore
#print axioms sparse_transports
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
