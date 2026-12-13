import NativeSeedPositiveRootCode

/-! Use one stream for the lower and upper endpoints. Its two subsequences
therefore have a common limit without any selection of limits. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
namespace Root

variable {X : Type} {Q : X → X → Prop} {e f i x : X}

def slot (n : Nat) : Nat × Bool := Nat.rec (motive := fun _ => Nat × Bool)
  (0,false) (fun _ p => if p.2 then (p.1.succ,false) else (p.1,true)) n

theorem even (k : Nat) : slot (k+k) = (k,false) := by
  refine Nat.rec (motive := fun j => slot (j+j) = (j,false)) rfl ?_ k
  intro j ih
  rw [Nat.succ_add]
  let next := fun p : Nat × Bool => if p.2 then (p.1.succ,false) else (p.1,true)
  change next (next (slot (j+j))) = _
  rw [ih]
  rfl

theorem odd (k : Nat) : slot (k+k).succ = (k,true) := by
  let next := fun p : Nat × Bool => if p.2 then (p.1.succ,false) else (p.1,true)
  change next (slot (k+k)) = _
  rw [even]
  rfl

theorem parity (n : Nat) : ∃ k, n=k+k ∨ n=(k+k).succ := by
  refine Nat.rec (motive := fun m => ∃ k, m=k+k ∨ m=(k+k).succ) ⟨0,.inl rfl⟩ ?_ n
  intro j ih
  obtain ⟨k,e|e⟩ := ih
  · exact ⟨k,.inr (congrArg Nat.succ e)⟩
  · exact ⟨k.succ,.inl (by rw [e,Nat.succ_add,Nat.add_succ])⟩

def sample (m n : Nat) : GaussianCode :=
  let a := bracket m (slot n).1
  realCode (if (slot n).2 then a.hi else a.lo) a.den

theorem low (m k : Nat) :
    sample m (k+k) = realCode (bracket m k).lo (bracket m k).den := by
  unfold sample
  rw [even]
  rfl

theorem high (m k : Nat) :
    sample m (k+k).succ = realCode (bracket m k).hi (bracket m k).den := by
  unfold sample
  rw [odd]
  rfl

theorem belongs (m n : Nat) :
    ∃ k u, n ≤ (k+k).succ ∧ ((bracket m k).lo ≤ u ∧ u ≤ (bracket m k).hi) ∧
      sample m n = realCode u (bracket m k).den := by
  obtain ⟨k,h|h⟩ := parity n
  · rw [h]
    exact ⟨k,_,Nat.le_succ _,⟨Nat.le_refl _,(bracket m k).ordered⟩,low m k⟩
  · rw [h]
    exact ⟨k,_,Nat.le_refl _,⟨(bracket m k).ordered,Nat.le_refl _⟩,high m k⟩

theorem rapid (h : Three Q e f i) {m : Nat} {u : Nat → X}
    (samples : ∀ n, PointEncoded Q e f i (sample m n) (u n)) :
    PointRapid Q e f i u := by
  refine ⟨sample m,samples,?_⟩
  intro n r s hr hs
  obtain ⟨j,a,l,ha,ea⟩ := belongs m r
  obtain ⟨k,b,t,hb,eb⟩ := belongs m s
  rw [ea,eb]
  exact Bracket.close h (bracket m j) (bracket m k) ha hb
    (Nat.le_trans ((nat_le_external h _ _).mp hr) l)
    (Nat.le_trans ((nat_le_external h _ _).mp hs) t)

theorem reindex (h : Three Q e f i) {u : Nat → X} (hu : PointRapidTo Q e f i u x)
    (g : Nat → Nat) (ge : ∀ n, n ≤ g n) : PointRapidTo Q e f i (fun n => u (g n)) x := by
  have later : ∀ {k n}, PointNatLE Q e f k n → PointNatLE Q e f k (g n) :=
    fun {k n} t => (nat_le_external h _ _).mpr (Nat.le_trans ((nat_le_external h _ _).mp t) (ge n))
  obtain ⟨⟨s,v,p⟩,d⟩ := hu
  refine ⟨⟨fun n => s (g n),fun n => v (g n),fun n _ _ a b => p n _ _ (later a) (later b)⟩,?_⟩
  intro c hc
  obtain ⟨k,f⟩ := d c hc
  exact ⟨k,fun n hn => f (g n) (later hn)⟩

theorem coupled (h : Three Q e f i) (uni : Uniform Q e f i) (m : Nat) :
    ∃ u v x, PointRapidTo Q e f i u x ∧ PointRapidTo Q e f i v x ∧
      ∀ k, PointEncoded Q e f i (realCode (bracket m k).lo (bracket m k).den) (u k) ∧
        PointEncoded Q e f i (realCode (bracket m k).hi (bracket m k).den) (v k) := by
  obtain ⟨w,hw⟩ := uni (sample m) (fun n => encode h _)
  have rap := rapid h hw
  obtain ⟨x,tends⟩ := h.point.limits.finish rap
  refine ⟨_,_,x,reindex h ⟨rap,tends⟩ (fun n => n+n) (fun n => Nat.le_add_right _ _),
    reindex h ⟨rap,tends⟩ (fun n => (n+n).succ) (fun n => Nat.le.step (Nat.le_add_right _ _)),?_⟩
  intro k
  rw [← low,← high]
  exact ⟨hw _,hw _⟩

theorem constant (h : Three Q e f i) {s : GaussianCode} (d : PointEncoded Q e f i s x) :
    PointRapidTo Q e f i (fun _ => x) x :=
  ⟨⟨fun _ => s,fun _ => d,fun n _ _ _ _ => h.self_near s n⟩,
    fun _ _ => ⟨0,fun _ _ => .inl rfl⟩⟩

#print axioms slot
#print axioms even
#print axioms odd
#print axioms parity
#print axioms low
#print axioms high
#print axioms belongs
#print axioms rapid
#print axioms reindex
#print axioms coupled
#print axioms constant
end Root
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
