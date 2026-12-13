import NativeFlowRootBounds

/-! Resample the targets far enough along their modulus for two
interleaved sequences of endpoints. The modulus need not be monotone. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
open Seed
open Seed.Root (distribute associate interchange permute)

namespace Moving

variable {X : Type} {Q : X → X → Prop} {e f i : X} {A D F : Nat → Nat}

def total (F : Nat → Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat) (F 0) (fun n t => t + F n.succ)

theorem total_le (F : Nat → Nat) {n k : Nat} (hn : n ≤ k) : F n ≤ total F k := by
  refine Nat.rec (motive := fun m => ∀ j, j ≤ m → F j ≤ total F m) ?_ ?_ k n hn
  · intro j h
    obtain rfl := Nat.eq_zero_of_le_zero h
    exact Nat.le_refl _
  · intro m ih j h
    rcases Nat.eq_or_lt_of_le h with rfl|lt
    · exact Nat.le_add_left _ _
    · exact Nat.le_trans (ih _ (Nat.le_of_succ_le_succ lt)) (Nat.le_add_right _ _)

def index (F : Nat → Nat) (k : Nat) := k + total F (rate (k+k).succ)

theorem late (F : Nat → Nat) (k : Nat) : k ≤ index F k := Nat.le_add_right _ _

theorem past (F : Nat → Nat) {n k : Nat} (hn : n ≤ (k+k).succ) : F (rate n) ≤ index F k :=
  Nat.le_trans (total_le F (rate_le hn)) (Nat.le_add_left _ _)

variable (pos : ∀ n, 0 < D n) (ge : ∀ n, D n ≤ A n)

def window (F : Nat → Nat) (k : Nat) : Interval (A (index F k)) (D (index F k)) k :=
  interval _ _ _ (pos _) (ge _)

def sample (F : Nat → Nat) (n : Nat) : GaussianCode :=
  let w := window pos ge F (Root.slot n).1
  Root.realCode (if (Root.slot n).2 then w.hi else w.lo) w.den

theorem low (F : Nat → Nat) (k : Nat) :
    sample pos ge F (k+k) =
      Root.realCode (window pos ge F k).lo (window pos ge F k).den := by
  unfold sample
  rw [Root.even]
  rfl

theorem high (F : Nat → Nat) (k : Nat) :
    sample pos ge F (k+k).succ =
      Root.realCode (window pos ge F k).hi (window pos ge F k).den := by
  unfold sample
  rw [Root.odd]
  rfl

theorem belongs (F : Nat → Nat) (n : Nat) :
    ∃ k u, n ≤ (k+k).succ ∧
      ((window pos ge F k).lo ≤ u ∧ u ≤ (window pos ge F k).hi) ∧
      sample pos ge F n = Root.realCode u (window pos ge F k).den := by
  obtain ⟨k,h|h⟩ := Root.parity n
  · rw [h]
    exact ⟨k,_,Nat.le_succ _,⟨Nat.le_refl _,(window pos ge F k).ordered⟩,low pos ge F k⟩
  · rw [h]
    exact ⟨k,_,Nat.le_refl _,⟨(window pos ge F k).ordered,Nat.le_refl _⟩,high pos ge F k⟩

theorem rapid (h : Three Q e f i) (speed : Modulus A D F) :
    RapidCode Q e f (sample pos ge F) := by
  intro n r s hr hs
  obtain ⟨j,a,l,ha,ea⟩ := belongs pos ge F r
  obtain ⟨k,b,t,hb,eb⟩ := belongs pos ge F s
  rw [ea,eb]
  let x := window pos ge F j
  let y := window pos ge F k
  have nj := Nat.le_trans hr l
  have nk := Nat.le_trans hs t
  have pj := past F nj
  have pk := past F nk
  apply Root.near_real h x.positive y.positive
  · exact x.near y (pos _) (ge _) (speed _ _ _ pj pk) ha.2 hb.1 nj nk
  · rw [Nat.mul_comm x.den y.den]
    exact y.near x (pos _) (ge _) (speed _ _ _ pk pj) hb.2 ha.1 nk nj

theorem coupled (h : Three Q e f i) (uni : Uniform Q e f i) (speed : Modulus A D F) :
    ∃ u v x, PointRapidTo Q e f i u x ∧ PointRapidTo Q e f i v x ∧
      ∀ k, PointEncoded Q e f i (Root.realCode (window pos ge F k).lo
        (window pos ge F k).den) (u k) ∧
        PointEncoded Q e f i (Root.realCode (window pos ge F k).hi
          (window pos ge F k).den) (v k) := by
  obtain ⟨w,hw⟩ := uni (sample pos ge F) (fun _ => encode h _)
  have rap : PointRapid Q e f i w := ⟨sample pos ge F,hw,fun _ _ _ a b =>
    rapid pos ge h speed _ _ _ ((nat_le_external h _ _).mp a) ((nat_le_external h _ _).mp b)⟩
  obtain ⟨x,tends⟩ := h.point.limits.finish rap
  refine ⟨_,_,x,Root.reindex h ⟨rap,tends⟩ (fun n => n+n) (fun _ => Nat.le_add_right _ _),
    Root.reindex h ⟨rap,tends⟩ (fun n => (n+n).succ) (fun _ => Nat.le.step (Nat.le_add_right _ _)),?_⟩
  intro k
  rw [← low,← high]
  exact ⟨hw _,hw _⟩

#print axioms total_le
#print axioms late
#print axioms past
#print axioms low
#print axioms high
#print axioms belongs
#print axioms rapid
#print axioms coupled
end Moving
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
