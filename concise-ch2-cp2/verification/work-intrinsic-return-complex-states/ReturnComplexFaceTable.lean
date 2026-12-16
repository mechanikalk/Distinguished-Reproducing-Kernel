import ReturnComplexFaceRow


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

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}
variable {V W Z P H J A₁ B₁ A₂ B₂ : X → Prop}

/-- Both tables identify the same unit by constant rows. The loop
    at the pole distinguishes the reciprocal presentation. -/
theorem cs_face_unit (h : rf_solution Q e K L) :
    (∀ i, (∃ o, ConstantRow K o i) ↔ i=e) ∧
    (∀ i, (∃ o, ConstantRow L o i) ↔ i=e) ∧ ¬ Pole K ∧ Pole L := by
  obtain ⟨_,o,M,g,r⟩ := po_sound (ev_solution_iff.mp (rf_solution_iff.mp h))
  obtain ⟨p,c⟩ := ex_reconstruct (gr_exact.mp g)
  have k := ((uf_test g).mp r).1
  obtain ⟨_,row,only,no,_⟩ := ir_mark p c
  obtain ⟨_,_,_,l,pole,_⟩ := po_pole_reply g r
  refine ⟨?_,?_,fun t => no (k.pole.mp t),pole⟩
  · exact fun i => ⟨fun ⟨a,u⟩ => only a i ((k.row a i).mp u),
      fun eq => ⟨o,eq.symm ▸ (k.row o e).mpr row⟩⟩
  exact fun i => ⟨fun ⟨a,u⟩ => ((l a i).mp u).2,
    fun eq => ⟨o,(l o i).mpr ⟨rfl,eq⟩⟩⟩

theorem cs_face_unmark (unit : ∀ i, (∃ o, ConstantRow K o i) ↔ i=e) :
    Agree (cs_face_other K) (cs_face_turn (Links K) e K) := by
  intro x y z
  constructor
  · rintro ⟨o,i,t,v⟩
    exact (unit i).mp ⟨o,t⟩ ▸ v
  obtain ⟨o,t⟩ := (unit e).mpr rfl
  exact fun v => ⟨o,e,t,v⟩

/-- Each computation takes only the table being transformed.
    In particular the inverse direction does not require Links K. -/
theorem cs_face_independent (h : rf_solution Q e K L) :
    Agree (cs_face_other K) L ∧ Agree (cs_face_other L) K := by
  obtain ⟨k,l,_⟩ := cs_face_unit h
  obtain ⟨q,r,_⟩ := rf_again h
  exact ⟨fun x y z => (cs_face_unmark k x y z).trans ((cs_face_both q).1 x y z),
    fun x y z => (cs_face_unmark l x y z).trans ((cs_face_both r).2 x y z)⟩

theorem cs_face_replace {I J : X → X → X → Prop} (h : rf_solution Q e K L)
    (a : Agree I K) (b : Agree J L) : rf_solution Q e I J := by
  have q := rf_exist.mpr ⟨e,K,L,h⟩
  obtain ⟨p,r,k,l⟩ := (rf_selection q).mp h
  exact (rf_selection q).mpr ⟨p,r,fun x y z => (a x y z).trans (k x y z),
    fun x y z => (b x y z).trans (l x y z)⟩

/-- Two changes of face restore each literal entry. One change
    exchanges the two distinct readings, even with repeated names. -/
theorem cs_face_involution (h : rf_solution Q e K L) :
    Agree (cs_face_other (cs_face_other K)) K ∧
    Agree (cs_face_other (cs_face_other L)) L ∧
    ¬ Agree (cs_face_other K) K ∧ ¬ Agree (cs_face_other L) L := by
  obtain ⟨kl,lk⟩ := cs_face_independent h
  obtain ⟨_,_,no,pole⟩ := cs_face_unit h
  have k := cs_face_replace h (fun _ _ _ => Iff.rfl) kl
  have l := cs_face_replace h lk (fun _ _ _ => Iff.rfl)
  exact ⟨(cs_face_independent k).2,(cs_face_independent l).1,
    fun eq => no (eq.pole.mp (kl.pole.mpr pole)),
    fun eq => no (lk.pole.mp (eq.pole.mpr pole))⟩

#print axioms cs_face_unit
#print axioms cs_face_unmark
#print axioms cs_face_independent
#print axioms cs_face_replace
#print axioms cs_face_involution
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
