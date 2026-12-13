import NativeRelationalFrameEndpoints

/-! The compatible subtables that yield either common reading form one exact, nondegenerate interval. -/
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

theorem Fits.interval (h : Fits K) (v : Reading K A) :
    Fits L ∧ Reading L A ↔ Subtable (Residue K) L ∧ Subtable L (RestoreLabels K) := by
  refine ⟨fun ⟨l,w⟩ => h.ends l v w,?_⟩
  rintro ⟨s,t⟩
  have b := completion_residue h.restore
  have j := (completion_interval h.restore.1 t).mpr fun x y z k => s x y z ((b x y z).mpr k)
  obtain ⟨_,_,_,m⟩ := j.1
  obtain ⟨q,r⟩ := subtable_readings (fixed_datum.mp m) t j.2.2
  exact ⟨completion_fits j,(h.endpoints v).2.2.2.1.imp
    (fun a x y z => (a x y z).trans (q x y z))
    (fun a x y z => (a x y z).trans (r x y z))⟩

theorem Fits.gap (h : Fits K) : ¬ Subtable (RestoreLabels K) (Residue K) := by
  obtain ⟨e,f,o,d⟩ := h.restore.1
  have v := residue_gap (fixed_datum.mp d)
  exact fun s => v.2 ((completion_residue h.restore e o e).mp (s _ _ _ v.1.1))

theorem Fits.complete (h : Fits K) (v : Reading K A) :
    Completion K (RestoreLabels K) ∧
    Agree (RestoreLabels K) (Reconstitute A) ∧
    Minimal (Residue K) ∧ Maximal (RestoreLabels K) ∧
    ¬ Subtable (RestoreLabels K) (Residue K) ∧
    ∀ L, Fits L ∧ Reading L A ↔ Subtable (Residue K) L ∧ Subtable L (RestoreLabels K) :=
  ⟨h.restore,(h.decode v).1,h.minimum,maximal_iff.mpr h.restore.1,h.gap,fun _ => h.interval v⟩

#print axioms Fits.interval
#print axioms Fits.gap
#print axioms Fits.complete
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational
