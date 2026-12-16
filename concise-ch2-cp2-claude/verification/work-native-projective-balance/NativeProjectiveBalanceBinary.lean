import NativeProjectiveBalanceAutomatic
import NativeProjectiveBalanceMarked

/-! Deleting every label other than the two distinguished by the constant row retains the projective readings and paired actions. It deletes every answer at the reference cell. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance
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
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

theorem Extract.subset (v : Extract K x y z) : K x y z := v.1

theorem extract_rows (x z : X) : ConstantRow K x z ↔ ConstantRow (Extract K) x z :=
  ⟨fun h y => ⟨h y,x,z,h,.inr rfl⟩,fun h y => (h y).1⟩

theorem extract_idempotent (K : X → X → X → Prop) :
    Agree (Extract (Extract K)) (Extract K) := by
  refine fun _ _ _ => ⟨Extract.subset,?_⟩
  rintro ⟨k,a,b,row,h⟩
  exact ⟨⟨k,a,b,row,h⟩,a,b,(extract_rows a b).mp row,h⟩

theorem extract_edges (K : X → X → X → Prop) :
    Equivalent (KernelEdges K) (KernelEdges (Extract K)) := by
  intro x y
  constructor
  · rintro ⟨z,w,k,r⟩
    exact ⟨z,w,⟨k,z,w,r,.inl rfl⟩,(extract_rows z w).mp r⟩
  · rintro ⟨z,w,k,r⟩
    exact ⟨z,w,k.1,(extract_rows z w).mpr r⟩

theorem extract_readings (K : X → X → X → Prop) :
    Agree (ReadQ K) (ReadQ (Extract K)) ∧ Agree (ReadS K) (ReadS (Extract K)) :=
  read_change (extract_edges K) extract_rows

theorem extract_reread (K : X → X → X → Prop) : Agree (Reread K) (Reread (Extract K)) :=
  reread_under (extract_edges K) extract_rows

theorem Fixed.extract (d : Fixed K e f o) : Admits (Extract K) e f o :=
  admits_iff.mpr ((filter_input_iff (fixed_datum.mp d) _).mpr
    ⟨(d.admits.label o).mpr (.inl rfl),(d.admits.label e).mpr (.inr rfl)⟩)

theorem Fixed.gap (d : Fixed K e f o) (z : X) : ¬ Extract K e e z := by
  intro k
  obtain ⟨a,b⟩ := distinct_reference (fixed_datum.mp d) k.1
  exact ((d.admits.label _).mp k.2).elim a b

theorem Fixed.actions (d : Fixed K e f o) (M N : X → X → Prop) :
    Action K o M N ↔ Action (Extract K) o M N :=
  filter_actions (fixed_datum.mp d) ((d.admits.label o).mpr (.inl rfl))
    ((d.admits.label e).mpr (.inr rfl)) M N

theorem Fixed.expand (d : Fixed K e f o) : Agree K (Expand (Extract K)) :=
  fun x y z => (datum_fixed (fixed_datum.mp d) x y z).trans
    ((extract_reread K x y z).trans (d.extract.returned x y z).symm)

#print axioms Extract.subset
#print axioms extract_rows
#print axioms extract_idempotent
#print axioms extract_edges
#print axioms extract_readings
#print axioms extract_reread
#print axioms Fixed.extract
#print axioms Fixed.gap
#print axioms Fixed.actions
#print axioms Fixed.expand
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance
