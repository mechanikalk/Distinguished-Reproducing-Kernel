import NativeCheckerStrength

/-! Interpreting the *points* as the statements they name. An actual
accepted one-key proof omits its conclusion even on the point side. -/
set_option genInjectivity false
set_option maxHeartbeats 3200000
set_option maxRecDepth 14000
namespace Concise.NativeIncidenceDiagram.LocalBook.PointCheck
open NativeIncidencePlane (Origin Radial Plus Numeral Both EitherBit)
open NativeClosureProof (Table Rule Question Proof)
variable {X : Type} {Q : X → X → Prop} {e f i o x y z : X}

open NativeClosureProof (Interpretation Holds Valid Models)
variable {U : Program X} {T : Table} {us : List X} {xs : List Nat}
variable {V : Interpretation} {n : Nat}

def names (Q : X → X → Prop) (e f : X) (V : Interpretation) (x : X) :=
  ∃ k, Numeral Q e f k x ∧ V k

theorem member (a : Coded Q e f xs us) (g : x ∈ us) :
    ∃ k, k ∈ xs ∧ Numeral Q e f k x := by
  unfold Coded at a
  induction a with
  | nil => nomatch g
  | cons key _ ih =>
    cases g with
    | head => exact ⟨_,.head _,key⟩
    | tail _ m =>
      obtain ⟨k,m,t⟩ := ih m
      exact ⟨k,.tail _ m,t⟩

theorem name_iff (h : Three Q e f i) (key : Numeral Q e f n x) :
    names Q e f V x ↔ V n := by
  refine ⟨?_,fun g => ⟨n,key,g⟩⟩
  rintro ⟨k,t,g⟩
  exact (numeral_iff h t key).mp rfl ▸ g

theorem names_hold (h : Three Q e f i) (a : Coded Q e f xs us) :
    (∀ x, x ∈ us → names Q e f V x) ↔ Holds V xs := by
  constructor
  · intro p
    unfold Coded at a
    induction a with
    | nil => exact fun _ g => nomatch g
    | cons key _ ih =>
      intro k hk
      cases hk with
      | head => exact (name_iff h key).mp (p _ (.head _))
      | tail _ m => exact ih (fun _ g => p _ (.tail _ g)) _ m
  · intro p z m
    obtain ⟨k,g,t⟩ := member a m
    exact ⟨k,t,p _ g⟩

theorem names_valid (h : Three Q e f i) (enc : Encoded Q e f T U) (m : Models V T) :
    ∀ r, r ∈ U → (∀ x, x ∈ r.1 → names Q e f V x) → names Q e f V r.2 := by
  unfold Encoded at enc
  induction enc with
  | nil => exact fun _ g => nomatch g
  | cons line _ ih =>
    intro s hs g
    cases hs with
    | head =>
      exact (name_iff h line.2).mpr (m _ (.head _) ((names_hold h line.1).mp g))
    | tail _ t => exact ih (fun _ a => m _ (.tail _ a)) _ t g

theorem name_missing (h : Three Q e f i) (a : Coded Q e f xs us)
    (key : Numeral Q e f n x) (g : n ∉ xs) : x ∉ us := by
  intro m
  obtain ⟨k,b,t⟩ := member a m
  exact g ((numeral_iff h t key).mp rfl ▸ b)

end Concise.NativeIncidenceDiagram.LocalBook.PointCheck
