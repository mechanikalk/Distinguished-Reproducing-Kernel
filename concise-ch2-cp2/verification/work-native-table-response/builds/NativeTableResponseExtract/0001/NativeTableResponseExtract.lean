import NativeTableResponseUncalibrated

/-! Read the compact metric before identifying the table. The readings
need only an anchor, a constant row and uniqueness of its output among
constant rows. Probe preservation already supplies that uniqueness for
a single-valued table. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
open Seed Generation AreaLaw
open PencilMoves (zero_axis)
variable {X : Type} {Q : X → X → Prop} {K : X → X → X → Prop} {e f o : X}

theorem extract_readings (p : Spine (KernelEdges K) e f o) (a : Anchor (KernelEdges K) e)
    (row : ConstantRow K o e) (unit : ∀ x z, ConstantRow K x z → z=e) :
    Agree (ReadQ K) (Projective.quadrance (KernelEdges K) e true) ∧
    Agree (ReadS K) (Projective.spread (KernelEdges K) e true) := by
  have no : ¬ Pole K := fun ⟨_,_,_,hit⟩ => clean p a _ hit
  have g : Equivalent (TableEdges K) (KernelEdges K) :=
    fun _ _ => ⟨fun h => h.elim (fun w => (no w.1).elim) And.right,fun h => .inr ⟨no,h⟩⟩
  have reading (x y q t : X) : Measure (TableEdges K) e true x y q t ↔
      Projective.metric (KernelEdges K) e true x y q t :=
    (measure_under g true).trans (measure_direct p a true x y q t)
  have at_unit (U : X → Prop) : (∃ v j, ConstantRow K v j ∧ U j) ↔ U e :=
    ⟨fun ⟨v,j,r,h⟩ => unit v j r ▸ h,fun h => ⟨o,e,row,h⟩⟩
  exact ⟨fun x y q => (at_unit (fun j => Distance (TableEdges K) j true x y q)).trans
      (exists_congr fun t => reading x y q t),
    fun x y t => (at_unit (fun j => Angle (TableEdges K) j true x y t)).trans
      (exists_congr fun q => reading x y q t)⟩

theorem extract_label (p : Spine Q e f o) (probes : PreservesProbes Q K)
    (one : ∀ x y z w, K x y z → K x y w → z=w) (row : ConstantRow K o e)
    (x z : X) (v : ConstantRow K x z) : z=e := by
  have zero (y : X) : Projective.pairing Q e o y o :=
    ⟨zero_axis p.origin,fun _ _ _ => ⟨fun h => (p.origin _ h).elim,fun h => (p.origin _ h).elim⟩⟩
  obtain ⟨_,_,g,_⟩ := pair_value p x o
  have same := (probe_equal p g (zero o)).mpr
    (adjoint_unique p (pair_hermitian p (zero x) g) (adjoint_zero p))
  exact one o o z e ((probes x o o o same z).mp (v o)) (row o)

theorem extract_unit (p : Spine Q e f o) (_resp : Responds Q e K) (probes : PreservesProbes Q K)
    (one : ∀ x y z w, K x y z → K x y w → z=w) (row : ConstantRow K o e)
    (x z : X) (v : ConstantRow K x z) : z=e :=
  extract_label p probes one row x z v

#print axioms extract_readings
#print axioms extract_label
#print axioms extract_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
