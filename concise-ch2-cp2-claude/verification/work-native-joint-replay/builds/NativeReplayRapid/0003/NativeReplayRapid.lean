import NativeReplayPencil

/-! One fixed rate suffices for all subsequent convergence tests. Extraction is
synchronized across several drawings and needs no scalar arithmetic. -/
set_option genInjectivity false
set_option maxHeartbeats 1800000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (Radial Plus Times Conjugate)
variable {X : Type} {Q : X → X → Prop} {e f i x y : X} {u v w : Nat → X}

def Rapid (Q : X → X → Prop) (e f i : X) (u : Nat → X) :=
  ∃ c : Nat → GaussianCode, (∀ n, Encoded Q e f i (c n) (u n)) ∧
    ∀ n r s, n≤r → n≤s → GaussianCode.Near (c r) (c s) n

def RapidTo (Q : X → X → Prop) (e f i : X) (u : Nat → X) (x : X) :=
  Rapid Q e f i u ∧ Tends Q e f i u x

def RapidGraph (Q : X → X → Prop) (e f i : X) (T : X → X → X → Prop) :=
  ∀ {u v w x y z}, RapidTo Q e f i u x → RapidTo Q e f i v y → RapidTo Q e f i w z →
    (∀ n, T (u n) (v n) (w n)) → T x y z

def Reached (Q : X → X → Prop) (e f i x : X) := ∃ u, DrawsTo Q e f i u x

/-- Only one endpoint of a radial incidence has to be approached. -/
def MeetsEdges (Q : X → X → Prop) (e f i : X) :=
  ∀ x y, Radial Q e x → Radial Q e y → Q x y →
    Reached Q e f i x ∨ Reached Q e f i y

structure RapidTests (Q : X → X → Prop) (e f i : X) : Prop where
  finish : ∀ {u}, Rapid Q e f i u → ∃ x, Tends Q e f i u x
  plus : RapidGraph Q e f i (Plus Q e f)
  times : RapidGraph Q e f i (Times Q e f)
  conjugate : ∀ {u v x y}, RapidTo Q e f i u x → RapidTo Q e f i v y →
    (∀ n, Conjugate Q e f (u n) (v n)) → Conjugate Q e f x y

theorem Rapid.drawings (h : Rapid Q e f i u) : Drawings Q e f i u := by
  obtain ⟨c,hu,hc⟩ := h
  exact ⟨c,fun n => ⟨n,hc n⟩,hu⟩

theorem RapidTo.drawsTo (h : RapidTo Q e f i u x) : DrawsTo Q e f i u x :=
  ⟨h.1.drawings,h.2⟩

theorem DrawingLimits.rapid (h : DrawingLimits Q e f i) : RapidTests Q e f i :=
  ⟨fun hu => h.complete hu.drawings,
   fun a b c => h.plus a.drawsTo b.drawsTo c.drawsTo,
   fun a b c => h.times a.drawsTo b.drawsTo c.drawsTo,
   fun a b => h.conjugate a.drawsTo b.drawsTo⟩

theorem DrawingLimits.meets (h : DrawingLimits Q e f i) : MeetsEdges Q e f i :=
  fun x _ hx _ _ => .inl (h.dense x hx)

theorem Tends.skip (h : Tends Q e f i u x) (φ : Nat → Nat) (hp : ∀ n, n≤φ n) :
    Tends Q e f i (fun n => u (φ n)) x := by
  intro q hq
  obtain ⟨N,hN⟩ := h q hq
  exact ⟨N,fun _ hn => hN _ (Nat.le_trans hn (hp _))⟩

theorem Drawings.skip (h : Drawings Q e f i u) (φ : Nat → Nat) (hp : ∀ n, n≤φ n) :
    Drawings Q e f i (fun n => u (φ n)) := by
  obtain ⟨c,hc,hu⟩ := h
  refine ⟨fun n => c (φ n),?_,fun _ => hu _⟩
  intro n
  obtain ⟨N,hN⟩ := hc n
  exact ⟨N,fun _ _ hr hs => hN _ _ (Nat.le_trans hr (hp _)) (Nat.le_trans hs (hp _))⟩

private def envelope (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | n+1 => max (f (n+1)) (envelope f n + 1)

private theorem covers (f : Nat → Nat) (n r : Nat) (h : n≤r) : f n≤envelope f r := by
  induction r with
  | zero =>
    have : n=0 := by omega
    subst n
    exact Nat.le_refl _
  | succ r ih =>
    rw [envelope]
    by_cases he : n=r+1
    · rw [he]
      exact Nat.le_max_left _ _
    · exact Nat.le_trans (Nat.le_succ_of_le (ih (by omega))) (Nat.le_max_right _ _)

theorem Drawings.fast_after (h : Drawings Q e f i u) :
    ∃ N : Nat → Nat, ∀ φ : Nat → Nat, (∀ n, N n≤φ n) → Rapid Q e f i (fun n => u (φ n)) := by
  obtain ⟨c,hc,hu⟩ := h
  let f n := Classical.choose (hc n)
  refine ⟨envelope f,fun φ hp => ⟨fun n => c (φ n),fun _ => hu _,?_⟩⟩
  intro n r s hr hs
  exact Classical.choose_spec (hc n) _ _ (Nat.le_trans (covers f n r hr) (hp r))
    (Nat.le_trans (covers f n s hs) (hp s))

theorem Drawings.rapid_subsequence (h : Drawings Q e f i u) :
    ∃ φ : Nat → Nat, (∀ n, n≤φ n) ∧ Rapid Q e f i (fun n => u (φ n)) := by
  obtain ⟨N,hN⟩ := Drawings.fast_after h
  exact ⟨fun n => max n (N n),fun _ => Nat.le_max_left _ _,hN _ (fun _ => Nat.le_max_right _ _)⟩

theorem RapidGraph.preserved {T : X → X → X → Prop} (h : RapidGraph Q e f i T) :
    Preserved Q e f i T := by
  intro a b c x y z ha hb hc hp
  obtain ⟨A,hA⟩ := Drawings.fast_after ha.1
  obtain ⟨B,hB⟩ := Drawings.fast_after hb.1
  obtain ⟨C,hC⟩ := Drawings.fast_after hc.1
  let φ n := n+A n+B n+C n
  have hφ : ∀ n, n≤φ n := by intro n; dsimp [φ]; omega
  exact h ⟨hA φ (by intro n; dsimp [φ]; omega),ha.2.skip φ hφ⟩
    ⟨hB φ (by intro n; dsimp [φ]; omega),hb.2.skip φ hφ⟩
    ⟨hC φ (by intro n; dsimp [φ]; omega),hc.2.skip φ hφ⟩ (fun n => hp _)

theorem RapidTests.star (h : RapidTests Q e f i) (ha : DrawsTo Q e f i u x)
    (hb : DrawsTo Q e f i v y) (hp : ∀ n, Conjugate Q e f (u n) (v n)) :
    Conjugate Q e f x y := by
  obtain ⟨A,hA⟩ := Drawings.fast_after ha.1
  obtain ⟨B,hB⟩ := Drawings.fast_after hb.1
  let φ n := n+A n+B n
  have hφ : ∀ n, n≤φ n := by intro n; dsimp [φ]; omega
  exact h.conjugate ⟨hA φ (by intro n; dsimp [φ]; omega),ha.2.skip φ hφ⟩
    ⟨hB φ (by intro n; dsimp [φ]; omega),hb.2.skip φ hφ⟩ (fun _ => hp _)

#print axioms RapidTests
#print axioms MeetsEdges
#print axioms Drawings.rapid_subsequence
#print axioms RapidGraph.preserved
end Concise.NativeIncidenceDiagram
