import ReturnShiftCounter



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


variable {L A B : X → X → X → Prop}


/-- The complete quadrance and spread relations use only the directed
    edges and the constant rows, on either sign. -/
theorem sh_measure (v : Equivalent (KernelEdges A) (KernelEdges K))
    (row : ∀ x z, ConstantRow A x z ↔ ConstantRow K x z) :
    Agree (ReadQ A) (ReadQ K) ∧ Agree (ReadS A) (ReadS K) := by
  have pole : Pole A ↔ Pole K := exists_congr fun x => exists_congr fun z =>
    and_congr (row x z) (v z z)
  have g : Equivalent (TableEdges A) (TableEdges K) := fun x y =>
    or_congr (and_congr pole (v.negative x y)) (and_congr (not_congr pole) (v x y))
  exact ⟨fun _ _ _ => exists_congr fun x => exists_congr fun z =>
    and_congr (row x z) (exists_congr fun _ => measure_under g true),
    fun _ _ _ => exists_congr fun x => exists_congr fun z =>
    and_congr (row x z) (exists_congr fun _ => measure_under g true)⟩

theorem sh_bin_metric (ne : e≠o)
    (v : ∀ x z, ConstantRow (sh_bin K e o) x z ↔ x=o ∧ z=e)
    (h : ∀ x z, ConstantRow K x z ↔ x=o ∧ z=e) :
    Agree (ReadQ (sh_bin K e o)) (ReadQ K) ∧ Agree (ReadS (sh_bin K e o)) (ReadS K) := by
  apply sh_measure _ (fun x z => (v x z).trans (h x z).symm)
  intro x y
  constructor
  · rintro ⟨z,w,cell,row⟩
    obtain ⟨rfl,rfl⟩ := (v _ _).mp row
    exact ⟨_,_,(cell.resolve_right (fun k => ne k.2.symm)).1,(h _ _).mpr ⟨rfl,rfl⟩⟩
  rintro ⟨z,w,cell,row⟩
  obtain ⟨rfl,rfl⟩ := (h _ _).mp row
  exact ⟨_,_,.inl ⟨cell,rfl⟩,(v _ _).mpr ⟨rfl,rfl⟩⟩

theorem sh_all_metric (du : Partners K L e f o) :
    let A := sh_bin K e o
    let B := sh_bin L e o
    Agree (ReadQ A) (ReadQ K) ∧ Agree (ReadS A) (ReadS K) ∧
    Agree (ReadQ B) (ReadQ K) ∧ Agree (ReadS B) (ReadS K) := by
  have r := datum_returns_at du.1
  have ne : e≠o := fun eq => r.spine.unit (eq.symm ▸ r.spine.origin)
  have old (x z : X) : ConstantRow K x z ↔ x=o ∧ z=e := by
    refine ⟨(datum_sound r.datum).constant z,?_⟩
    rintro ⟨rfl,rfl⟩
    exact r.1.1
  obtain ⟨aq,as'⟩ := sh_bin_metric ne (sh_bin_old r).2.1 old
  obtain ⟨bq,bs⟩ := sh_bin_metric ne (sh_bin_new du).2.1 (fun _ _ => sh_const du)
  obtain ⟨p,anc,ab,k,l⟩ := partners_iff.mp du
  obtain ⟨kq,ks⟩ := read_both p anc ab true k
  obtain ⟨lq,ls⟩ := read_both p anc ab false l
  exact ⟨aq,as',fun x y z => (bq x y z).trans ((lq x y z).trans (kq x y z).symm),
    fun x y z => (bs x y z).trans ((ls x y z).trans (ks x y z).symm)⟩

#print axioms sh_measure
#print axioms sh_bin_metric
#print axioms sh_all_metric
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
