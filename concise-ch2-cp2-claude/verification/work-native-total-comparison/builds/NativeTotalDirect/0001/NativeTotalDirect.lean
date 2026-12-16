import NativeTotalRows

/-! A direct comparison records an actual completed scan. Closure under diagonal reuse
is needed only for the converse implication and follows from recovered commutativity. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
variable {X : Type} {Q : X → X → Prop} {K : X → X → X → Prop}
variable {e f o x y z u v : X}

def DirectRead (Q : X → X → Prop) (K : X → X → X → Prop) (e f o x y z : X) :=
  ∃ h t b, ShiftEntry Q e f o e e h ∧ RunTo Q K e f o t ∧
    ShiftEntry Q e f o x y b ∧ PencilTrack Q e f o b h z t

theorem direct_sound (h : DirectRead Q K e f o x y z) : SightRead Q K e f o x y z := by
  obtain ⟨k,t,b,tick,stop,entry,path⟩ := h
  exact fun _ closed => closed x y z ⟨k,t,b,tick,.inl stop,entry,path⟩

theorem direct_rows (sy : ∀ {x y}, Q x y → Q y x) (K : X → X → X → Prop) (e f o : X)
    (l : SameRow Q x u) (r : SameRow Q y v) (z : X) :
    DirectRead Q K e f o x y z ↔ DirectRead Q K e f o u v z :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl
      (and_congr (total_shift_probes (total_probe_rows sy l r)) Iff.rfl))

theorem direct_observe (p : Spine Q e f o) (K : X → X → X → Prop) :
    Agree (DirectRead Q K e f o) (Observe Q K e f o) :=
  fun _ _ z => exists_congr fun h => exists_congr fun t => exists_congr fun b =>
    and_congr Iff.rfl (and_congr (run_to_iff p.thin K e f o t)
      (and_congr Iff.rfl (pencil_track p b h z t)))

theorem direct_iff (p : Spine Q e f o) (c : Abelian Q e f) (K : X → X → X → Prop) :
    Agree (DirectRead Q K e f o) (SightRead Q K e f o) := by
  intro x y z
  refine ⟨direct_sound,fun h => h (DirectRead Q K e f o) ?_⟩
  rintro a b w ⟨k,t,i,tick,stop,entry,path⟩
  refine ⟨k,t,i,tick,?_,entry,path⟩
  rcases stop with done|prior
  · exact done
  exact (run_to_iff p.thin K e f o t).mpr
    (scan_diagonal p c ((direct_observe p K e e t).mp prior))

#print axioms DirectRead
#print axioms direct_sound
#print axioms direct_rows
#print axioms direct_observe
#print axioms direct_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
