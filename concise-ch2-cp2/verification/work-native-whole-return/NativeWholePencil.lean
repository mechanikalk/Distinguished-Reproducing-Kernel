import NativeWholeSteps

/-! Fixing a pencil of readings detects the perpendicular direction and permits its reversal. -/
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

variable {D : X → X → Prop}

def QuietAt (Q : X → X → Prop) (x : X) (D : X → X → Prop) :=
  ∀ u v, D u v → Same Q x u v

theorem quiet_perp (p : Spine Q e f o) (nx : ¬ Origin Q x) (quiet : QuietAt Q x D)
    (yz : D y z) (neg : HalfTurn Q y z) : Same Q x o y := by
  obtain ⟨_,_,g,_⟩ := pair_value p y x
  obtain ⟨_,_,h,_⟩ := pair_value p z x
  obtain rfl := (pencil_iff p g h).mp (.inr (quiet _ _ yz))
  have zero := p.pin (p.double_zero ⟨o,p.origin,turn_pair p neg g h⟩)
  exact axes_probe p nx (origin_pair p x) (zero ▸ g)

theorem quiet_pair (p : Spine Q e f o) (nx : ¬ Origin Q x) (ny : ¬ Origin Q y)
    (r : Same Q x o y) (l : QuietAt Q x D) (m : QuietAt Q y D) (uv : D u v) :
    SameRow Q u v := by
  have cross : ¬ Aligned Q x y := fun k =>
    p.own_probe ny ((p.aligned_probe nx ny k _ _).mp r)
  exact p.separates nx ny cross (l _ _ uv) (m _ _ uv)

theorem quiet_motion (p : Spine Q e f o) (k : PreservesProbes Q K) (nx : ¬ Origin Q x) :
    ∃ D u v, Transport K D ∧ QuietAt Q x D ∧ D u v ∧ ¬ SameRow Q u v := by
  have keep : PreservesProbes Q (Projective.pairing Q e) :=
    fun _ _ _ _ s => probe_pair p s
  obtain ⟨D,u,v,t,xx,uv,n⟩ := free_motion_of_spine p keep x
  have d := (probe_symmetry_iff p).mpr t
  exact ⟨D,u,v,⟨d.1,d.2.1,fun l r => k _ _ _ _ (d.2.2 l r)⟩,
    fun _ _ yz => probe_pencil p nx (d.2.2 yz xx),uv,n⟩

theorem quiet_reversal (p : Spine Q e f o) (k : PreservesProbes Q K)
    (nx : ¬ Origin Q x) (ny : ¬ Origin Q y) (r : Same Q x o y) :
    ∃ D z, Transport K D ∧ QuietAt Q x D ∧ D y z ∧ HalfTurn Q y z := by
  obtain ⟨D,z,d,xx,yz,neg⟩ := silent_reversal_live p ny r
  exact ⟨D,z,⟨d.1,d.2.1,fun l m => k _ _ _ _ (d.2.2 l m)⟩,
    fun _ _ uv => probe_pencil p nx (d.2.2 uv xx),yz,neg⟩

#print axioms QuietAt
#print axioms quiet_perp
#print axioms quiet_pair
#print axioms quiet_motion
#print axioms quiet_reversal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
