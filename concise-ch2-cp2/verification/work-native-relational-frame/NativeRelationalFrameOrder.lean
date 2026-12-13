import NativeRelationalFrameChannels

/-! Among compatible extensions and restrictions preserving incidence the least compatible table is the residue and the greatest is the unique full datum. The original solution can equivalently be selected by maximality. -/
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

def Minimal (K : X → X → X → Prop) :=
  Fits K ∧ ∀ L, Subtable L K → Equivalent (KernelEdges K) (KernelEdges L) → Subtable K L

def Maximal (K : X → X → X → Prop) :=
  Fits K ∧ ∀ L, Fits L → Subtable K L → Equivalent (KernelEdges K) (KernelEdges L) → Subtable L K

theorem completion_interval (h : Recovered L) (s : Subtable K L) :
    Completion K L ↔ Subtable (Residue L) K := by
  obtain ⟨_,_,_,d⟩ := id h
  have t := residue_minimum (fixed_datum.mp d) s
  exact ⟨fun j => t.mp j.2.2,fun j => ⟨h,s,t.mpr j⟩⟩

theorem completion_residue (h : Completion K L) : Agree (Residue K) (Residue L) := by
  have s := h.2.1
  have b := (completion_interval h.1 s).mp h
  have sub {A B : X → X → X → Prop} (t : Subtable A B) : Subtable (Residue A) (Residue B) := by
    rintro x y z ⟨k,⟨w,r⟩|r⟩
    · exact ⟨t _ _ _ k,.inl ⟨w,fun y => t _ _ _ (r y)⟩⟩
    · exact ⟨t _ _ _ k,.inr fun y => t _ _ _ (r y)⟩
  exact fun x y z => ⟨sub s x y z,fun r => sub b _ _ _ ((residue_idempotent L x y z).mpr r)⟩

theorem Fits.minimum (h : Fits K) : Minimal (Residue K) := by
  have t := h.restore
  have s : Subtable (Residue K) (RestoreLabels K) := fun _ _ _ v => t.2.1 _ _ _ v.1
  have b := completion_residue t
  have u := (completion_interval t.1 s).mpr fun x y z => (b x y z).mpr
  refine ⟨completion_fits u,?_⟩
  intro L r g
  have a : Completion L (RestoreLabels K) :=
    ⟨t.1,fun x y z v => s _ _ _ (r x y z v),fun x y => (u.2.2 x y).trans (g x y)⟩
  exact fun x y z v => (completion_interval t.1 a.2.1).mp a x y z ((b x y z).mp v)

theorem minimal_iff : Minimal K ↔ Fits K ∧ Agree K (Residue K) := by
  refine ⟨fun h => ⟨h.1,fun x y z => ⟨h.2 _ (fun _ _ _ v => v.1) (residue_edges K) x y z,
    And.left⟩⟩,?_⟩
  rintro ⟨h,b⟩
  refine ⟨h,?_⟩
  intro L s g
  have t := h.restore
  have a : Completion L (RestoreLabels K) :=
    ⟨t.1,fun x y z v => t.2.1 _ _ _ (s x y z v),fun x y => (t.2.2 x y).trans (g x y)⟩
  have r := (completion_interval t.1 a.2.1).mp a
  exact fun x y z v => r _ _ _ ((completion_residue t x y z).mp ((b x y z).mp v))

theorem maximal_iff : Maximal K ↔ Recovered K := by
  constructor
  · rintro ⟨h,g⟩
    have t := h.restore
    exact restore_iff.mpr ⟨h,fun x y z => ⟨t.2.1 _ _ _,
      g _ (restore_iff.mp t.1).1 t.2.1 t.2.2.reverse x y z⟩⟩
  intro h
  refine ⟨(restore_iff.mp h).1,?_⟩
  intro L l s g
  have t := l.restore
  have a : Completion K (RestoreLabels L) :=
    ⟨t.1,fun x y z v => t.2.1 _ _ _ (s x y z v),fun x y => (t.2.2 x y).trans (g x y).symm⟩
  exact fun x y z v => ((restore_iff.mp h).2 x y z).mpr
    ((completion_restored a x y z).mp (t.2.1 x y z v))

#print axioms Minimal
#print axioms Maximal
#print axioms completion_interval
#print axioms completion_residue
#print axioms Fits.minimum
#print axioms minimal_iff
#print axioms maximal_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational
