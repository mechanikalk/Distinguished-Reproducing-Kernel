import NativeFlowNorm

/-! Only a cofinal sample of each rapid code stream is requested.
A finite set of streams can be sampled at the same indices by composition. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
open Seed
open NativeIncidencePlane (Origin Radial Plus Times Conjugate)
variable {X : Type} {Q : X → X → Prop} {e f i x y z a b : X}
variable {C D E : Nat → GaussianCode} {U V W : Nat → X}

def Sample (Q : X → X → Prop) (e f i : X) :=
  ∀ C : Nat → GaussianCode, RapidCode Q e f C →
    ∃ (s : Nat → Nat) (U : Nat → X), (∀ n, n ≤ s n) ∧ Realizes Q e f i (fun n => C (s n)) U

theorem uniform_sample (h : Three Q e f i) (uni : Uniform Q e f i) : Sample Q e f i := by
  intro C _
  obtain ⟨U,g⟩ := uniform_streams h uni C
  exact ⟨id,U,fun _ => Nat.le_refl _,g⟩

theorem RapidCode.later (r : RapidCode Q e f C) (s : Nat → Nat) (late : ∀ n, n ≤ s n) :
    RapidCode Q e f (fun n => C (s n)) :=
  fun n a b ha hb => r n _ _ (Nat.le_trans ha (late a)) (Nat.le_trans hb (late b))

theorem RapidCode.finish (r : RapidCode Q e f C) (h : Three Q e f i)
    (v : Realizes Q e f i C U) : ∃ x, PointRapidTo Q e f i U x := by
  have fast : PointRapid Q e f i U := ⟨C,v,(speed_iff h).mp r⟩
  obtain ⟨x,t⟩ := h.point.limits.finish fast
  exact ⟨x,fast,t⟩

namespace Sample
variable (sm : Sample Q e f i)
include sm

theorem pair (c : RapidCode Q e f C) (d : RapidCode Q e f D) :
    ∃ (s : Nat → Nat) (U V : Nat → X), (∀ n, n ≤ s n) ∧
    Realizes Q e f i (fun n => C (s n)) U ∧ Realizes Q e f i (fun n => D (s n)) V := by
  obtain ⟨s,U,late,u⟩ := sm C c
  obtain ⟨t,V,past,v⟩ := sm _ (d.later s late)
  exact ⟨fun n => s (t n),fun n => U (t n),V,fun n => Nat.le_trans (past n) (late _),
    fun n => u (t n),v⟩

theorem triple (c : RapidCode Q e f C) (d : RapidCode Q e f D) (g : RapidCode Q e f E) :
    ∃ (s : Nat → Nat) (U V W : Nat → X), (∀ n, n ≤ s n) ∧
    Realizes Q e f i (fun n => C (s n)) U ∧ Realizes Q e f i (fun n => D (s n)) V ∧
    Realizes Q e f i (fun n => E (s n)) W := by
  obtain ⟨s,U,V,late,u,v⟩ := sm.pair c d
  obtain ⟨t,W,past,w⟩ := sm _ (g.later s late)
  exact ⟨fun n => s (t n),fun n => U (t n),fun n => V (t n),W,
    fun n => Nat.le_trans (past n) (late _),fun n => u (t n),fun n => v (t n),w⟩

theorem through (h : Three Q e f i) {T : X → X → X → Prop}
    (act : PointGraph Q e f i T) : Through Q e f i T := by
  intro C D E x y z xc yd ze each
  obtain ⟨s,_,_,_,late,u,v,w⟩ := sm.triple xc.1 yd.1 ze.1
  apply act (arrive_rapid h (xc.later s late) u) (arrive_rapid h (yd.later s late) v)
    (arrive_rapid h (ze.later s late) w)
  intro n
  obtain ⟨_,_,_,a,b,c,t⟩ := each (s n)
  exact h.code_unique a (u n) ▸ h.code_unique b (v n) ▸ h.code_unique c (w n) ▸ t

theorem star (h : Three Q e f i) (cx : Arrive Q e f i C x) (dy : Arrive Q e f i D y)
    (each : ∀ n, ∃ a b, PointEncoded Q e f i (C n) a ∧ PointEncoded Q e f i (D n) b ∧
      Conjugate Q e f a b) : Conjugate Q e f x y := by
  obtain ⟨s,_,_,late,u,v⟩ := sm.pair cx.1 dy.1
  apply h.point.limits.conjugate (arrive_rapid h (cx.later s late) u)
    (arrive_rapid h (dy.later s late) v)
  intro n
  obtain ⟨_,_,a,b,t⟩ := each (s n)
  exact h.code_unique a (u n) ▸ h.code_unique b (v n) ▸ t

end Sample

#print axioms Sample
#print axioms uniform_sample
#print axioms RapidCode.finish
#print axioms Sample.pair
#print axioms Sample.triple
#print axioms Sample.through
#print axioms Sample.star
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
