import NativeRechartDual

/-! An actual reading on the silent transverse class suffices to distinguish
the movable probes. Both radial families are recovered before using motions
of the whole plane. -/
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


theorem distinguish_local (ho : Origin Q o) (sy : ∀ {x y}, Q x y → Q y x)
    (ax : ExchangeAxes Q e f)
    (read : ∀ x, ∃ a, ImagePoint Q e o a ∧ ReadPair Q e o x e a)
    (low : ∀ x, Radial Q e x → Same Q f o x)
    (pin : ∀ x a, Same Q f o x → ImagePoint Q e o a → ReadPair Q e o x e a → x=a) :
    Distinguished Q e f o := by
  have origin (z : X) (hz : Origin Q z) : z=o := by
    apply pin z o (low z (zero_axis hz)) (.inl rfl)
    exact ⟨zero_axis ho,fun _ _ _ _ _ _ _ =>
      ⟨fun h => (ho _ h).elim,fun h => (hz _ h).elim⟩⟩
  have axis (x : X) (h : Same Q f o x) : ImagePoint Q e o x ∧ Radial Q e x := by
    obtain ⟨a,i,r⟩ := read x
    exact (pin x a h i r).symm ▸ (show ImagePoint Q e o a ∧ Radial Q e a from ⟨i,r.1⟩)
  obtain ⟨_,d,ef,_⟩ := ax
  obtain ⟨_,u⟩ := d.left o
  have fix := origin _ ((d.origin u).mp ho) ▸ u
  have high (t : X) (r : Radial Q f t) : ImagePoint Q f o t := by
    obtain ⟨a,g,_,ra⟩ := d.flip.ray ef r
    exact image_under d ef fix g (axis a (low a ra)).1 origin ho
  have moved {M : X → X → Prop} {t : X} (m : Generation.Parallel Q M) (mo : M o o) (mt : M e t) : Radial Q e t := by
    suffices h : Same Q f o t from (axis t h).2
    intro w rw
    refine ⟨fun h => (ho w h).elim,fun h => ?_⟩
    have nw : ¬ Origin Q w := fun z => z _ (sy h)
    have ne : ¬ Origin Q e := by
      intro z
      have s : Same Q w o e := fun _ _ =>
        ⟨fun k => (ho _ k).elim,fun k => (z _ k).elim⟩
      exact ho w (((m.compare nw mo mt).mp s w (.inl rfl)).mpr h)
    have nf : ¬ Origin Q f := fun z => ne ((d.origin ef).mpr z)
    exact ((m.compare nf mo mt).mp (low _ (.inl rfl)) w rw).mpr h
  intro x y hx ry _ iy eq
  have fx : Same Q f o x := by
    rcases hx with q|r
    · exact fun w rw => ⟨fun h => (ho _ h).elim,fun h => (q w rw (high w rw) h).elim⟩
    exact low x r
  apply pin x y fx iy
  refine ⟨ry,?_⟩
  intro M a b m mo ma mb
  have change (ny : ¬ Origin Q y) := (m.compare ny ma mb).mp ident y (.inl rfl)
  have same : Q y a ↔ Q y b :=
    ⟨fun h => sy ((change (fun z => z _ h)).mp (sy h)),
      fun h => sy ((change (fun z => z _ h)).mpr (sy h))⟩
  exact same.trans (eq _ (moved m mo mb) ⟨M,m,mo,mb⟩).symm

#print axioms distinguish_local
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
