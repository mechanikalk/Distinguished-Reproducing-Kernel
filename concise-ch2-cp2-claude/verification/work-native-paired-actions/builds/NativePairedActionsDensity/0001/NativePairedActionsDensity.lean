import NativePairedActionsBalance
import NativePairedActionsChord
import NativePairedActionsSegment

/-! Every available chord gives the same cubic output. When no width
is available the translated point and its cube are both the origin. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
open NativeIncidencePlane (Origin Plus Times)
open PencilMoves (zero_axis)
variable {X : Type} {Q : X → X → Prop} {e f o x h w u v t d i c z : X}

theorem chord_balance (p : Spine Q e f o) (ex : Plus Q e f e x h)
    (sq : Times Q e f h h i) (cu : Times Q e f i h c) (ch : Chord Q e x w u v t d) :
    Balance Q e w v t d z ↔ z=c := by
  obtain ⟨_,vt⟩ := p.product ch.2.2.2.2.1 ch.2.2.1.2.1
  exact balance_iff p ((width_iff p ex).mp ch.1)
    (p.product_nonzero (ch.2.1.nonzero p) ch.2.2.2.1 vt) vt (ch.formula p vt) sq cu

theorem density_iff (p : Spine Q e f o) (ex : Plus Q e f e x h)
    (sq : Times Q e f h h i) (cu : Times Q e f i h c) :
    Density Q e x z ↔ z=c := by
  rcases p.split ex.1 with zero|nh
  · obtain rfl := p.pin zero
    have no : ¬ ∃ w, Width Q e x w := by
      rintro ⟨_,m⟩
      have ow := (width_iff p ex).mp m
      exact p.unit ((p.incidence.rays.single ow
        (p.times_zero_left (product_axes ow).2)).symm ▸ p.origin)
    obtain rfl := p.incidence.rays.single cu (p.times_zero_right (product_axes cu).1)
    exact ⟨fun s => s.elim (fun ⟨_,_,_,_,_,g,_⟩ => (no ⟨_,g.1⟩).elim)
      (fun g => p.pin g.2),fun eq => .inr ⟨no,eq.symm ▸ p.origin⟩⟩
  · obtain ⟨_,_,_,_,_,ch⟩ := chord_exists p ex nh
    exact ⟨fun s => s.elim (fun ⟨_,_,_,_,_,k,b⟩ => (chord_balance p ex sq cu k).mp b)
        (fun g => (g.1 ⟨_,ch.1⟩).elim),
      fun eq => .inl ⟨_,_,_,_,_,ch,(chord_balance p ex sq cu ch).mpr eq⟩⟩

#print axioms chord_balance
#print axioms density_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
