import NativeAxisFoundation
import NativeAxisProper

/-! A point-only account of the rule table and its verification.
Quantifying over all assignments includes any later strengthening
of the assertions at the checker addresses. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Axis
open NativeIncidencePlane (Origin Radial Plus Times)
variable {X : Type} {Q : X → X → Prop} {e f i o x y z a b c d u v w t k l : X}

variable {V W : X → Prop}

structure Internal (Q : X → X → Prop) (e f : X) : Prop where
  logic : Laws Q e f
  proper : ∀ t, Initial Q e f t → ∀ a b, Entry Q e f t a b → ¬ Hit Q e f b a
  classify : ∀ t, Initial Q e f t → ∀ V,
    Support Q e f t V ∧ (∃ x, V x) ↔ ∀ x, V x ↔ Mark Q e f x
  recover : ∀ t, Initial Q e f t → ∀ V, Support Q e f t V → ∀ o, Origin Q o →
    ∀ b, V b ↔ Repairs Q e f t V o b

theorem internal (h : Frame Q e f i) : Internal Q e f := by
  refine ⟨laws h,fun _ => proper_direct h,fun _ g _ => initial_support_iff h g,?_⟩
  intro t g V sup o ho b
  obtain ⟨_,r⟩ := initial_rooted h g
  exact (laws h).repair t V o b r.manual (proper_direct h g) sup ho

theorem internal_iff (g : Bare Q e f i) : Internal Q e f ↔ UniqueMachine Q e f := by
  refine ⟨fun a => a.logic.unique,fun u => ?_⟩
  exact internal (i:=i) ⟨g.no_box,g.moves,g.reflection,g.projection,
    (Machine.uniqueness_iff g.moves g.reflection g.projection g.no_box).mp u⟩

/-- The equation has a nonempty solution on the initial table and
determines the truth of every address once one is true. -/
theorem Internal.solution (g : Internal Q e f) :
    ∃ t, Initial Q e f t ∧ Manual Q e f t ∧
      (∀ d, Initial Q e f d → d=t) ∧ Support Q e f t (Mark Q e f) ∧
      (∃ a, Mark Q e f a) ∧ ∀ V, Support Q e f t V → (∃ x, V x) →
        ∀ b, V b ↔ Mark Q e f b := by
  obtain ⟨t,seed,manual,one⟩ := g.logic.seed
  have eq := (g.classify t seed (Mark Q e f)).mpr (fun _ => Iff.rfl)
  exact ⟨t,seed,manual,one,eq.1,eq.2,fun _ u a => (g.classify t seed _).mp ⟨u,a⟩⟩

/-- The empty assignment is a separate solution of the bare equation. -/
theorem empty_support (h : Frame Q e f i) (g : Initial Q e f t) :
    Support Q e f t (fun _ => False) := by
  obtain ⟨_,r⟩ := initial_rooted h g
  exact (r.support_iff h).mpr (fun _ => ⟨False.elim,And.right⟩)

def WithVerification (Q : X → X → Prop) (e f : X) (V : X → Prop) (x : X) :=
  V x ∧ ∀ t, Initial Q e f t → (¬ ∃ a, Entry Q e f t a x) → Internal Q e f

theorem reinsert (h : Frame Q e f i) (V : X → Prop) (x : X) :
    WithVerification Q e f V x ↔ V x :=
  ⟨And.left,fun v => ⟨v,fun _ _ _ => internal h⟩⟩

theorem preserve {U : X → Prop} (g : ∀ x, V x ↔ U x) (s : Support Q e f t V) :
    Support Q e f t U := by
  intro b
  constructor
  · intro ub
    obtain ⟨a,rule,inputs⟩ := (s b).mp ((g b).mpr ub)
    exact ⟨a,rule,fun _ k => (g _).mp (inputs _ k)⟩
  · rintro ⟨a,rule,inputs⟩
    exact (g b).mp ((s b).mpr ⟨a,rule,fun _ k => (g _).mpr (inputs _ k)⟩)

/-- Recovery applies to the strengthened meaning. An assertion at a
new output includes the correctness of the mechanisms used here. -/
theorem return_verification (h : Frame Q e f i) (g : Initial Q e f t)
    (s : Support Q e f t V) (ho : Origin Q o) :
    let U := WithVerification Q e f V
    Support Q e f t U ∧ (∀ b, V b ↔ Repairs Q e f t U o b) ∧
    ∀ b, (¬ ∃ a, Entry Q e f t a b) → U b → Internal Q e f := by
  have stable := preserve (fun x => (reinsert h V x).symm) s
  exact ⟨stable,fun b => (reinsert h V b).symm.trans ((internal h).recover t g _ stable o ho b),
    fun _ missing u => u.2 t g missing⟩

#print axioms internal
#print axioms internal_iff
#print axioms Internal.solution
#print axioms return_verification
end Concise.NativeIncidenceDiagram.LocalBook.Axis
