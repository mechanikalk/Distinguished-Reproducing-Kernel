import NativeCompleteBook

/-! Computing an occupied table inside itself recovers the anchor. The test for a stopping value is arbitrary. -/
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
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {h : X} {B : X → Prop}

theorem KeepsOutput.anchor (g : KeepsOutput K e f o B) : Anchor (KernelEdges K) e := by
  have p := g.spine
  have ops := Seed.moves p.incidence p.moves
  have re : Radial (KernelEdges K) e e := .inl rfl
  obtain ⟨_,_,_,h,t,_,tick,stop,_,track⟩ := g.2.1
  have positive := g.positive tick stop track
  have stay := panel_left p (p.unit_left re)
  have row : ConstantRow K o e :=
    fun y => g.2.2 o y e ⟨h,t,e,tick,stop,
      (shift_entry p o y e).mpr (p.origin_form y),positive.loops stay stay⟩
  obtain ⟨b,neg⟩ := ops.solve p.origin re (zero_axis p.origin)
  have shift := (p.incidence.projective_plus p.moves _ _ _).mpr (ops.commute p.origin neg)
  have hit := g.2.2 b e o ⟨h,t,o,tick,stop,
    (shift_entry p b e o).mpr (p.unit_form neg),positive.zero p⟩
  exact ⟨o,b,p.origin,shift.1,shift.2.2.2,o,e,hit,row⟩

theorem evolve_probes (Q : X → X → Prop) (e f o : X) (B : X → Prop) :
    PreservesProbes Q (Evolve Q e f o B) := by
  intro x y u v same z
  constructor
  · rintro ⟨h,t,b,tick,stop,⟨a,M,r,g,s⟩,path⟩
    exact ⟨h,t,b,tick,stop,⟨a,M,r,fun D d => (same D d).symm.trans (g D d),s⟩,path⟩
  rintro ⟨h,t,b,tick,stop,⟨a,M,r,g,s⟩,path⟩
  exact ⟨h,t,b,tick,stop,⟨a,M,r,fun D d => (same D d).trans (g D d),s⟩,path⟩

theorem evolve_clock (p : Spine Q e f o) (a : Anchor Q e)
    (two : Plus Q e f e e h) (x y z : X) :
    Evolve Q e f o B x y z ↔ ∃ t, B t ∧ AtClock Q e f o h t x y z := by
  have tick := (shift_entry p e e _).mpr (p.unit_form two)
  have row (b : X) := (shift_entry p x y b).trans (row_factor p a x y b).symm
  constructor
  · rintro ⟨_,t,b,k,s,r,track⟩
    exact ⟨t,s,b,(row b).mp r,entry_unique p k tick ▸ track⟩
  rintro ⟨t,s,b,r,track⟩
  exact ⟨h,t,b,tick,s,(row b).mpr r,track⟩

#print axioms KeepsOutput.anchor
#print axioms evolve_probes
#print axioms evolve_clock
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
