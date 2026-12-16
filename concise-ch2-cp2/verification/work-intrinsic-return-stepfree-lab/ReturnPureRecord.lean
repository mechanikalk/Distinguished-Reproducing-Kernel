import ReturnPureRecordTables

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

variable {L : X → X → X → Prop}
variable {s n g : X}

variable {A B : X → X → X → X → Prop} {r q : X}

/-- A single recording step. The first growth stage is written
    directly as the update of the empty rows. The verified bit must
    survive in every nonempty radially closed fixed state. -/
def pure_record (K : X → X → X → Prop) (P : Prop) :=
  ∃ x, Growth.Step K (Origin (Links K)) x ∧ ReadsBit K (VerifiedBit K P) x ∧
    AtUnit K x ∧ ∀ S : X → Prop, Range.Fixed K S → S x

/-- The least class of propositions containing P and closed under
    both recording operations. No numerical index or choice of face
    is needed, and the operations may be interleaved arbitrarily. -/
def pure_chain (K L : X → X → X → Prop) (P R : Prop) :=
  ∀ C : Prop → Prop, C P →
    (∀ T, C T → C (pure_record K T)) →
    (∀ T, C T → C (pure_record L T)) → C R

variable {P R T : Prop}

theorem pure_chain_start (K L : X → X → X → Prop) (P : Prop) : pure_chain K L P P :=
  fun _ b _ _ => b

theorem pure_chain_next (c : pure_chain K L P R) :
    pure_chain K L P (pure_record K R) ∧ pure_chain K L P (pure_record L R) :=
  ⟨fun C b i j => i R (c C b i j),fun C b i j => j R (c C b i j)⟩

theorem pure_chain_append (c : pure_chain K L P R) (d : pure_chain K L R T) :
    pure_chain K L P T :=
  fun C b i j => d C (c C b i j) i j

/-- Reading a single layer needs no return hypothesis. -/
theorem pure_record_read (h : pure_record K P) : P := by
  obtain ⟨_,_,bit,unit,_⟩ := h
  obtain ⟨_,label,u⟩ := bit.2.mpr unit
  exact label.2.mpr u

theorem pure_chain_read (c : pure_chain K L P R) : R → P :=
  c (fun T => T → P) id (fun _ f h => f (pure_record_read h))
    (fun _ f h => f (pure_record_read h))

/-- In any fixed state, an existing member yields a diagonal via
    the radial hull. The entire empty row then puts the origin in
    that state, so the next update contains the unit. -/
theorem pure_record_write (h : pure_record_ready K e) (hp : P) : pure_record K P := by
  obtain ⟨o,z,row,d,diag⟩ := h
  have u : AtUnit K e := ⟨o,z,row o⟩
  have b : AtBit K e := .inr u
  have v : VerifiedBit K P := ⟨e,⟨b,⟨fun _ => u,fun _ => hp⟩⟩,u⟩
  refine ⟨e,.inr ⟨o,o,z,z,row o⟩,⟨b,⟨fun _ => u,fun _ => v⟩⟩,u,?_⟩
  rintro S ⟨⟨x,sx⟩,fix⟩
  obtain ⟨_,_,a,_,_,_,xx,_⟩ := (fix x).mp sx
  have so : S o := (fix o).mpr ⟨x,.inl sx,e,a,o,x,row o,xx,row o,xx,row x⟩
  exact (fix e).mpr ⟨e,.inr ⟨o,o,so,so,row o⟩,d,d,e,e,diag,diag,diag,diag,diag⟩

theorem pure_chain_iff (sol : rf_solution Q e K L) (c : pure_chain K L P R) : R ↔ P := by
  obtain ⟨k,l⟩ := pure_record_tables sol
  exact ⟨pure_chain_read c,c (fun T => P → T) id
    (fun _ f p => pure_record_write k (f p)) (fun _ f p => pure_record_write l (f p))⟩

theorem pure_register (P : Prop) (proof : P) :
    ∀ (Y : Type) (G : Y → Y → Prop) (E : Y) (U V : Y → Y → Y → Prop),
      rf_solution G E U V → ∀ T, pure_chain U V P T → T :=
  fun _ _ _ _ _ sol _ c => (pure_chain_iff sol c).mpr proof

/-- Every endpoint is readable and may be recorded on either face. -/
theorem pure_chain_extend (sol : rf_solution Q e K L) (c : pure_chain K L P R) :
    (R ↔ P) ∧
    (pure_chain K L P (pure_record K R) ∧ (pure_record K R ↔ P)) ∧
    (pure_chain K L P (pure_record L R) ∧ (pure_record L R ↔ P)) :=
  ⟨pure_chain_iff sol c,⟨(pure_chain_next c).1,pure_chain_iff sol (pure_chain_next c).1⟩,
    ⟨(pure_chain_next c).2,pure_chain_iff sol (pure_chain_next c).2⟩⟩

/-- The entire recovery rule can itself be recorded to arbitrary depth. -/
theorem pure_chain_return (sol : rf_solution Q e K L) :
    ∀ T, pure_chain K L
      (∀ (Y : Type) (G : Y → Y → Prop) (E : Y) (U V : Y → Y → Y → Prop),
        rf_solution G E U V → ∀ P R, pure_chain U V P R → (R ↔ P)) T → T :=
  pure_register _ (fun _ _ _ _ _ h _ _ c => pure_chain_iff h c) X Q e K L sol

#print axioms pure_record
#print axioms pure_chain
#print axioms pure_chain_start
#print axioms pure_chain_next
#print axioms pure_chain_append
#print axioms pure_record_read
#print axioms pure_chain_read
#print axioms pure_record_write
#print axioms pure_chain_iff
#print axioms pure_register
#print axioms pure_chain_extend
#print axioms pure_chain_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
