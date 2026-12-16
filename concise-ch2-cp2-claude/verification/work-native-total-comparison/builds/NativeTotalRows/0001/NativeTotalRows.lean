import NativeSightBook

/-! Equal incidence rows preserve the entire observation, including recursively returned diagonal values. -/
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

theorem total_probe_rows (sy : ∀ {x y}, Q x y → Q y x) (l : SameRow Q x u)
    (r : SameRow Q y v) : SameProbes Q x y u v := by
  intro D d
  obtain ⟨t,yt⟩ := d.total y
  have eq : Q t x ↔ Q t u :=
    ⟨fun h => sy ((l t).mp (sy h)),fun h => sy ((l t).mpr (sy h))⟩
  exact (probe_hit_row sy d yt (j:=y) (fun _ => Iff.rfl)).trans
    (eq.trans (probe_hit_row sy d yt r).symm)

theorem total_shift_probes (p : SameProbes Q x y u v) :
    ShiftEntry Q e f o x y b ↔ ShiftEntry Q e f o u v b := by
  constructor
  · rintro ⟨a,M,r,s,t⟩
    exact ⟨a,M,r,fun D d => (p D d).symm.trans (s D d),t⟩
  rintro ⟨a,M,r,s,t⟩
  exact ⟨a,M,r,fun D d => (p D d).trans (s D d),t⟩

theorem total_read_probes (Q : X → X → Prop) (K : X → X → X → Prop) (e f o : X) :
    PreservesProbes Q (SightRead Q K e f o) := by
  have move {a b c u v : X} (p : SameProbes Q a b u v) (h : SightRead Q K e f o a b c) :
      SightRead Q K e f o u v c := by
    intro L closed
    refine h (fun i j z => ∀ r s, SameProbes Q i j r s → L r s z) ?_ u v p
    rintro i j z ⟨k,t,w,tick,stop,entry,path⟩ r s same
    exact closed r s z ⟨k,t,w,tick,stop.imp id (fun prev => prev e e (fun _ _ => Iff.rfl)),
      (total_shift_probes same).mp entry,path⟩
  intro x y u v p z
  exact ⟨move p,move (fun D d => (p D d).symm)⟩

theorem total_read_rows (sy : ∀ {x y}, Q x y → Q y x) (K : X → X → X → Prop) (e f o : X)
    (l : SameRow Q x u) (r : SameRow Q y v) (z : X) :
    SightRead Q K e f o x y z ↔ SightRead Q K e f o u v z :=
  total_read_probes Q K e f o x y u v (total_probe_rows sy l r) z

#print axioms total_probe_rows
#print axioms total_shift_probes
#print axioms total_read_probes
#print axioms total_read_rows
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
