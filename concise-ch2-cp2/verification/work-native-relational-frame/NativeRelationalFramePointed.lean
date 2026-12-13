import NativeRelationalFrameBootstrap

/-! The unlabelled incidence relation with a single unit supplies the measurements. The origins and transverse points are quantified internally. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational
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

theorem Pointed.bootstrap (d : Pointed Q e)
    (w : Agree A (Projective.quadrance Q e true) ∨ Agree A (Projective.spread Q e true)) :
    let K := RestoreTable Q e
    Agree K (Reconstitute A) ∧ Maximal K ∧ Minimal (Residue K) ∧
    (∀ x y q t, Flow.Rebuild A x y q t ↔ Projective.metric Q e true x y q t) ∧
    ∃ f o, RealizesTable Q e f o K ∧ Calculates K e f o A ∧ Calculates (Residue K) e f o A ∧
      ∀ L, Fits L ∧ Reading L A ↔ Subtable (Residue K) L ∧ Subtable L K := by
  intro K
  obtain ⟨f,o,h⟩ := pointed_iff.mp d
  obtain ⟨q,t⟩ := h.readings
  have v : Reading K A := w.imp (fun a x y z => (a x y z).trans (q x y z).symm)
    (fun a x y z => (a x y z).trans (t x y z).symm)
  have m := subtable_decode h.1 (L:=K) (fun _ _ _ => id) (fun _ _ => Iff.rfl) v
  have j : Maximal K := maximal_iff.mpr ⟨_,_,_,fixed_datum.mpr h.1⟩
  have g := datum_restored h.1
  refine ⟨m.1,j,j.1.minimum,(h.presents.bootstrap w).2.2.2,_,_,h,m.2.1,m.2.2.1,?_⟩
  intro L
  apply (j.1.interval v).trans
  exact and_congr Iff.rfl ⟨fun s x y z k => (g x y z).mpr (s x y z k),
    fun s x y z k => (g x y z).mp (s x y z k)⟩

theorem full_iff (t : ∀ x y, ∃ z, K x y z) : Fits K ↔ Recovered K := by
  refine ⟨fun h => restore_iff.mpr ⟨h,?_⟩,fun h => (restore_iff.mp h).1⟩
  obtain ⟨_,_,_,m⟩ := h.restore.1
  have u := (datum_sound (fixed_datum.mp m)).functional
  refine fun x y z => ⟨h.restore.2.1 x y z,?_⟩
  intro j
  obtain ⟨w,k⟩ := t x y
  exact (u _ _ _ _ (h.restore.2.1 _ _ _ k) j) ▸ k

theorem competing (d : Datum K e f o) :
    let J := Projective.form (KernelEdges K) e true
    Responds J e f o ∧ (∀ M N, Action K o M N ↔ Action J o M N) ∧
    (∀ x y q t, Ratios K e f o x y q t ↔ Ratios J e f o x y q t) ∧
    Agree (Walk J e f o) K ∧ ¬ Fits J := by
  intro J
  have a := first_example d
  have m : Matches J K e f o := ⟨d,a.1.incidence.reverse⟩
  have r := (first_frame d).reach
  have b := (first_obstruction d).2.2.2
  exact ⟨m.responds r,a.2.1,b.1,m.response r,
    fun t => b.2.2.1 ((full_iff a.2.2.2.1).mp t)⟩

#print axioms Pointed.bootstrap
#print axioms full_iff
#print axioms competing
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational
