import NativeFlowSampleBase

/-! Sample the even and odd codes with the same indices, then interleave
the resulting points. Both endpoints inherit a single chosen limit. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
open Seed
open NativeIncidencePlane (Origin Radial Plus Times Conjugate)
variable {X : Type} {Q : X → X → Prop} {e f i x y z a b : X}
variable {C D E : Nat → GaussianCode} {U V W : Nat → X}

namespace Sample

theorem interleave (sm : Sample Q e f i) (h : Three Q e f i)
    (r : RapidCode Q e f C) :
    ∃ (s : Nat → Nat) (U V : Nat → X) (x : X), (∀ n, n ≤ s n) ∧
    PointRapidTo Q e f i U x ∧ PointRapidTo Q e f i V x ∧
    ∀ k, PointEncoded Q e f i (C (s k+s k)) (U k) ∧
      PointEncoded Q e f i (C (s k+s k).succ) (V k) := by
  have even (n : Nat) : n ≤ n+n := Nat.le_add_right _ _
  have odd (n : Nat) : n ≤ (n+n).succ := Nat.le.step (even n)
  obtain ⟨s,U,V,late,u,v⟩ := sm.pair (r.later _ even) (r.later _ odd)
  let idx := fun n => s (Root.slot n).1 + s (Root.slot n).1
  let p := fun n => if (Root.slot n).2 then (idx n).succ else idx n
  let W := fun n => if (Root.slot n).2 then V (Root.slot n).1 else U (Root.slot n).1
  have le (n : Nat) : n ≤ p n := by
    obtain ⟨k,g|g⟩ := Root.parity n
    · unfold p idx
      rw [g,Root.even]
      exact Nat.add_le_add (late k) (late k)
    · unfold p idx
      rw [g,Root.odd]
      exact Nat.succ_le_succ (Nat.add_le_add (late k) (late k))
  have enc : Realizes Q e f i (fun n => C (p n)) W := by
    intro n
    change PointEncoded Q e f i (C (p n)) (W n)
    obtain ⟨k,g|g⟩ := Root.parity n
    · unfold p idx W
      rw [g,Root.even]
      exact u k
    · unfold p idx W
      rw [g,Root.odd]
      exact v k
  obtain ⟨x,lim⟩ := (r.later p le).finish h enc
  refine ⟨s,_,_,x,late,Root.reindex h lim _ even,Root.reindex h lim _ odd,?_⟩
  intro k
  unfold W
  rw [Root.even,Root.odd]
  exact ⟨u k,v k⟩

theorem square (sm : Sample Q e f i) (h : Three Q e f i) {A D F : Nat → Nat}
    (pos : ∀ n, 0 < D n) (ge : ∀ n, D n ≤ A n) (speed : Modulus A D F)
    (lim : PointRapidTo Q e f i U z)
    (enc : Realizes Q e f i (fun n => Root.realCode (A n) (D n)) U) :
    ∃ x, Conjugate Q e f x x ∧ Times Q e f x x z := by
  obtain ⟨s,V,W,x,late,lo,hi,g⟩ := sm.interleave h (Moving.rapid pos ge h speed)
  let idx := fun n => Moving.index F (s n)
  have target := Root.reindex h lim idx (fun n => Nat.le_trans (late n) (Moving.late F _))
  have each (n : Nat) : Conjugate Q e f (V n) (V n) ∧ Times Q e f (V n) (W n) (U (idx n)) := by
    obtain ⟨low,high⟩ := g n
    rw [Moving.low] at low
    rw [Moving.high] at high
    exact Moving.exact_product h (Moving.window pos ge F (s n))
      (pos _) low high (enc (idx n))
  exact ⟨x,h.point.limits.conjugate lo lo (fun n => (each n).1),
    h.point.limits.times lo hi target (fun n => (each n).2)⟩

end Sample

#print axioms Sample.interleave
#print axioms Sample.square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
