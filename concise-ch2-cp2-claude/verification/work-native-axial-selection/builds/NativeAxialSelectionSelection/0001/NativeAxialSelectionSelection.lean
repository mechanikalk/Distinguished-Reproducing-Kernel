import NativeAxialSelectionUnmarked

/-! The comparison-preserving correspondences fixing the unit act on the entire scalar axis by identity or adjoint. Both occur, and the adjoint exchanges the two inferred phases. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

structure AxialSelection (A : X → X → X → Prop) (Q : X → X → Prop) (e f o : X) : Prop where
  test : PhaseReading A e f o
  turn : ∀ x, TablePhase A x ↔ PhaseImage Q e x
  generator : ∀ x, TablePhase A x ↔ Generator Q e x
  orbits : ∀ x y, Radial Q e x → Radial Q e y → (MarkOrbit A e x y ↔ TwoMarks A e o x y)
  pair : ∃ i j, i≠j ∧ HalfTurn Q i j ∧ Adjoint Q e f i j ∧
    (∀ x, TablePhase A x ↔ x=i ∨ x=j) ∧
    (∃ D, Transport A D ∧ D e e ∧ D i j ∧ D j i ∧
      Crosses (Dual Q e true) D ∧ Crosses (Dual Q e false) D)
  action : ∀ D, Transport A D → D e e →
    (∀ {x y}, Radial Q e x → D x y → x=y) ∨
    (∀ {x y}, Radial Q e x → D x y → Adjoint Q e f x y)

theorem select_axes (g : PhaseTests Q e f o) (vA : RowGraph Q e f o A) :
    AxialSelection A Q e f o := by
  have h := g.1.geometry
  have p := h.spine
  have anc := h.anchor
  obtain ⟨c,i,k⟩ := (phases_iff p anc).mp g.2
  obtain ⟨j,a,m,s⟩ := generator_phase p anc c k
  have n := phase_distinct p anc a m s
  have eq (x : X) := table_phase_image h vA x
  have pi := (phase_image_iff (x:=i) p anc).mpr ⟨j,a,m,s⟩
  have pj := (phase_image_iff (x:=j) p anc).mpr (phase_reverse p a m s)

  have test := phase_read_iff.mpr ⟨origin_iff.mpr (graph_tests h vA),
    move_phase_tests g (mutually_presented h vA)⟩
  refine ⟨test,eq,table_generator h vA g.2.1,fun _ _ => axial_orbits h vA c,
    ⟨i,j,n,half_of_sum p s,a,?_,_,axial_reflection h vA c,twin_pivot p,
      adjoint_motion p a,adjoint_motion p (a.reverse p),crosses_twin p c true,crosses_twin p c false⟩,
    fun _ => axial_action h vA c a n⟩
  intro x
  refine (eq x).trans ⟨fun b => ?_,fun u => u.elim (fun t => t.symm ▸ pi) (fun t => t.symm ▸ pj)⟩
  obtain ⟨_,b',u,v⟩ := (phase_image_iff p anc).mp b
  have d : SamePolynomial Q e f i x := ⟨_,_,_,_,a,b',m,u,s,v⟩
  exact (central_roots p (fun t => c t) d).imp Eq.symm (fun t => adjoint_unique p t a)

theorem reading_selection (g : PhaseReading A e f o) :
    AxialSelection A (Mutual A) e f o :=
  select_axes (phase_read_iff.mp g).2 g.1.reading.graph

theorem selection_iff (h : FactorGeometry Q e f o) (vA : RowGraph Q e f o A) :
    PhaseTests Q e f o ↔ AxialSelection A Q e f o :=
  ⟨fun g => select_axes g vA,
    fun d => move_phase_tests (phase_read_iff.mp d.test).2 (mutually_presented h vA).reverse⟩

theorem phase_witness : PhaseReading A e f o ↔ BoundedReading A e f o ∧ ∃ x, TablePhase A x := by
  refine phase_bounded.trans ⟨?_,?_⟩
  · rintro ⟨b,i,g⟩
    have v := b.1.reading
    exact ⟨b,i,(table_triangle v.geometry v.graph i).mpr
      ((generator_readout v.geometry v.graph b.2.1).mp g)⟩
  rintro ⟨b,i,g⟩
  have v := b.1.reading
  exact ⟨b,i,(generator_readout v.geometry v.graph b.2.1).mpr
    ((table_triangle v.geometry v.graph i).mp g)⟩

#print axioms AxialSelection
#print axioms select_axes
#print axioms reading_selection
#print axioms selection_iff
#print axioms phase_witness
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
