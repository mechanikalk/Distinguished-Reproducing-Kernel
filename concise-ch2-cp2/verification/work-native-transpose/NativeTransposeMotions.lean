import NativeTransposeCompletion

/-! Read undirected contact directly from occurrences of one label. Two argument reversals preserve the whole table and transport its contacts. -/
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

def Touches (K : X → X → X → Prop) (o x y : X) := K x y o ∨ K y x o

def DistinctRows (K : X → X → X → Prop) :=
  ∀ {x y}, (∀ t z, K x t z ↔ K y t z) → ¬ x≠y

def CellMotions (K : X → X → X → Prop) (e f o : X) :=
  let Q := Touches K o
  (∃ D M, Crosses K D ∧ Crosses K M ∧ Chain D M e f ∧ Chain D M f e ∧
    ∀ k x, Corner Q e f k → Radial Q k x → Chain D M x x) ∧
  ∀ x, ∃ D M y, Crosses K D ∧ Crosses K M ∧ Chain D M x y ∧ ImagePoint Q e o y

theorem Transport.touches (m : Transport K M) (o : X) :
    Bridge (Touches K o) (Touches K o) M :=
  ⟨m.1,m.2.1,fun dx dy => or_congr (m.2.2 dx dy o) (m.2.2 dy dx o)⟩

theorem Transport.separates (m : Transport K M) (r : DistinctRows K)
    (dx : M x u) (dy : M y u) : ¬ x≠y := by
  apply r
  intro t z
  obtain ⟨_,a⟩ := m.1 t
  exact (m.2.2 dx a z).trans (m.2.2 dy a z).symm

theorem CellMotions.moves (h : CellMotions K e f o) (r : DistinctRows K) :
    Exchangeable K ∧ ExchangeAxes (Touches K o) e f ∧ Rotation (Touches K o) e o := by
  obtain ⟨⟨_,_,d,m,a,b,c⟩,v⟩ := h
  refine ⟨⟨_,d⟩,⟨_,Transport.touches (d.chain m) o,a,b,fun k x => c _ _ k x⟩,?_⟩
  intro x
  obtain ⟨_,_,_,p,q,t,g⟩ := v x
  exact ⟨_,_,Transport.touches (p.chain q) o,t,g,fun _ => Transport.separates (p.chain q) r t⟩

theorem Crosses.includeChain (d : Crosses K D) (v : M x y) :
    Chain (Chain M D) (Reverse D) x y := by
  obtain ⟨w,h⟩ := d.1 y
  exact ⟨w,⟨y,v,h⟩,h⟩

theorem TransposeTest.contacts (h : TransposeTest K e f o) :
    Equivalent (KernelEdges K) (Touches K o) := by
  intro x y
  have t := h.1.1
  exact ⟨fun l => .inl ((t.edge x y).mp l),fun l =>
    l.elim (t.edge x y).mpr (fun v => t.core.symm _ _ ((t.edge y x).mpr v))⟩

theorem TransposeTest.separates (h : TransposeTest K e f o) : DistinctRows K := by
  intro x y eq
  apply h.1.1.spine.thin
  exact fun t => (h.1.1.edge x t).trans ((eq t o).trans (h.1.1.edge y t).symm)

theorem TransposeTest.moves (h : TransposeTest K e f o) : CellMotions K e f o := by
  obtain ⟨_,d⟩ := h.1.2
  obtain ⟨s,v⟩ := direct_dual.mp ((transpose_model.mp h).under h.contacts)
  have p := s.1.spine
  obtain ⟨⟨_,m,a,b,c⟩,t⟩ := along_direct p s.from_contact ((commute_abelian p).mp s.2.1) true v
  refine ⟨⟨_,_,d.after m,d.flip,d.includeChain a,d.includeChain b,
    fun _ _ j k => d.includeChain (c _ _ j k)⟩,?_⟩
  intro x
  obtain ⟨_,_,l,w,r,_⟩ := t x
  exact ⟨_,_,_,d.after l,d.flip,d.includeChain w,(spine_image p _).mpr r⟩

#print axioms Touches
#print axioms DistinctRows
#print axioms CellMotions
#print axioms Transport.touches
#print axioms Transport.separates
#print axioms CellMotions.moves
#print axioms Crosses.includeChain
#print axioms TransposeTest.contacts
#print axioms TransposeTest.separates
#print axioms TransposeTest.moves
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
