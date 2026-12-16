import NativeRelationalFrameMinimum

/-! The unmarked input test characterizes precisely the subtables with an incidence-preserving solution. Including the reverse containment singles out the full solutions. -/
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

def Fits (K : X → X → X → Prop) :=
  ∃ x e, ConstantRow K x e ∧ Pointed (KernelEdges K) e ∧
    Subtable K (RestoreTable (KernelEdges K) e)

def Completion (K L : X → X → X → Prop) :=
  Recovered L ∧ Subtable K L ∧ Equivalent (KernelEdges L) (KernelEdges K)

theorem completion_fits (h : Completion K L) : Fits K := by
  obtain ⟨⟨e,f,o,t⟩,s,g⟩ := h
  have d := fixed_datum.mp t
  have j : RealizesTable (KernelEdges K) e f o L := ⟨d,g.reverse⟩
  exact ⟨o,e,(contains_row d s g _ _).mpr ⟨rfl,rfl⟩,⟨_,_,j.presents⟩,
    fun x y z k => (j.restore x y z).mp (s x y z k)⟩

theorem fits_iff : Fits K ↔ ∃ L, Completion K L := by
  refine ⟨?_,fun ⟨_,h⟩ => completion_fits h⟩
  rintro ⟨_,e,_,h,s⟩
  obtain ⟨_,_,u⟩ := pointed_iff.mp h
  exact ⟨_,⟨_,_,_,fixed_datum.mpr u.1⟩,s,u.2.reverse⟩

theorem completion_restored (h : Completion K L) : Agree L (RestoreLabels K) := by
  obtain ⟨⟨_,_,_,t⟩,s,g⟩ := h
  exact subtable_restore (fixed_datum.mp t) s g

theorem Fits.restore (h : Fits K) : Completion K (RestoreLabels K) := by
  obtain ⟨L,j⟩ := fits_iff.mp h
  have t := completion_restored j
  obtain ⟨⟨_,_,_,m⟩,s,g⟩ := j
  have d := fixed_datum.mp m
  obtain ⟨p,a,c,u⟩ := datum_iff.mp d
  have r := regenerate p a c (K:=RestoreLabels K)
    (fun x y z => (t x y z).symm.trans (u x y z))
    (L:=Dual (KernelEdges L) _ false) (fun _ _ _ => Iff.rfl)
  exact ⟨⟨_,_,_,fixed_datum.mpr r.1⟩,fun x y z k => (t x y z).mp (s x y z k),
    fun x y => (t.edges x y).symm.trans (g x y)⟩

theorem fits_unique : Fits K ↔ Completion K (RestoreLabels K) ∧
    ∀ L, Completion K L → Agree L (RestoreLabels K) :=
  ⟨fun h => ⟨h.restore,fun _ => completion_restored⟩,fun h => completion_fits h.1⟩

theorem restore_iff : Recovered K ↔ Fits K ∧ Agree K (RestoreLabels K) := by
  constructor
  · intro h
    have j : Completion K K := ⟨h,fun _ _ _ => id,fun _ _ => Iff.rfl⟩
    exact ⟨completion_fits j,completion_restored j⟩
  · rintro ⟨h,r⟩
    obtain ⟨_,_,_,t⟩ := h.restore.1
    obtain ⟨p,a,c,u⟩ := datum_iff.mp (fixed_datum.mp t)
    have g := regenerate p a c (K:=K)
      (fun x y z => (r x y z).trans (u x y z))
      (L:=Dual (KernelEdges (RestoreLabels K)) _ false) (fun _ _ _ => Iff.rfl)
    exact ⟨_,_,_,fixed_datum.mpr g.1⟩

#print axioms Fits
#print axioms Completion
#print axioms completion_fits
#print axioms fits_iff
#print axioms completion_restored
#print axioms Fits.restore
#print axioms fits_unique
#print axioms restore_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational
