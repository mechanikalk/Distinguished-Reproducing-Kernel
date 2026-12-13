import NativePositiveRules
import NativePositiveFinitePlane
import NativePositiveMetric

/-! The checker, its instructions and their justification are themselves
statements. Keep the conditional rule of inference separate from the
assertion that the premises hold in a particular marked geometry. -/
set_option genInjectivity false
set_option maxHeartbeats 3000000
namespace Concise.NativeIncidenceDiagram.LocalBook
open NativeClosureProof (Table Rule Question Interpretation Holds Valid Models Entails)
open NativeIncidencePlane (Origin)
open ReplayRules (Truth)
variable {X : Type} {Q : X → X → Prop} {e f i o : X}
variable {T : Table} {V : Interpretation} {w : Nat → X} {v : Nat → Bool}

def SupportedExactly (T : Table) (V : Interpretation) :=
  ∀ n, V n ↔ ∃ r, r ∈ T ∧ r.2=n ∧ Holds V r.1

structure OnPoints (Q : X → X → Prop) (e f : X) (T : Table) (V : Interpretation)
    (w : Nat → X) : Prop where
  pins : Pins Q e f w
  meaning : ∀ n, w n=e ↔ V n
  premises : ∀ xs, (Formula.wiresOn xs).Draw Q e f w e ↔ Holds V xs
  instruction : ∀ r, (Formula.instruction r).Draw Q e f w e ↔ Valid V r
  table : (Formula.manual T).Draw Q e f w e
  read : ∀ q, (Formula.question q).Draw Q e f w e ↔ (Holds V q.1 → Holds V q.2)
  replay : ∀ q p, LocalCheck.check T q p=true → (Formula.question q).Draw Q e f w e

/-- These are propositions about the previous rule table and interpretation.
The quantification over questions includes all accepted scripts and all
unsuccessful searches, not only the designated one-step repairs. -/
structure Certificate (Q : X → X → Prop) (e f i : X) (T : Table) (V : Interpretation) : Prop where
  original : Three Q e f i
  laws : DirectLaws Q e f i
  signals : ∀ x, Idempotent Q e f x ↔ NativeIncidencePlane.Bit Q e x
  algebra : ∀ a, ∀ w, Pins Q e f w →
    ∃ z, Idempotent Q e f z ∧ ∀ y, Formula.Draw Q e f w a y ↔ y=z
  proofRules : RuleLaws Provable
  pointRules : RuleLaws (Forced Q e f)
  signed : SignedMetricLaws Q e f
  positive : ∀ x, DrawnPoint Q e f i x → ¬ Q x x
  exactSupport : SupportedExactly T V
  oneStep : LocalCheck.Single T V
  instructions : ∀ r, r ∈ T → r.2 ∉ r.1 ∧ Valid V r ∧
    ∃ k, LocalCheck.check T (r.1,[r.2]) [k]=true
  logic : ∀ a, Forced Q e f a ↔ Provable a
  checker : ∀ q, ((∃ p, LocalCheck.check T q p=true) ↔ Entails T q) ∧
    (Forced Q e f (Formula.consequence T q) ↔ ∃ p, LocalCheck.check T q p=true) ∧
    (Provable (Formula.consequence T q) ↔ ∃ p, LocalCheck.check T q p=true)
  represented : ∃ w, OnPoints Q e f T V w

theorem SupportedExactly.models (g : SupportedExactly T V) : Models V T :=
  fun r hr hp => (g r.2).mpr ⟨r,hr,rfl,hp⟩

theorem SupportedExactly.single (g : SupportedExactly T V) (miss : ∀ r, r ∈ T → r.2 ∉ r.1) :
    LocalCheck.Single T V :=
  (LocalCheck.single_iff miss).mpr (fun n => (g n).mp)

private theorem premise_iff (g : ∀ n, Truth v n ↔ V n) (xs : List Nat) :
    Holds (Truth v) xs ↔ Holds V xs :=
  ⟨fun h j hj => (g j).mp (h j hj),fun h j hj => (g j).mpr (h j hj)⟩

private theorem rule_iff (g : ∀ n, Truth v n ↔ V n) (r : Rule) :
    Valid (Truth v) r ↔ Valid V r :=
  ⟨fun h u => (g r.2).mp (h ((premise_iff g _).mpr u)),
    fun h u => (g r.2).mpr (h ((premise_iff g _).mp u))⟩

theorem Three.on_points (h : Three Q e f i) (ho : Origin Q o)
    (g : ∀ n, Truth v n ↔ V n) (m : Models V T) :
    OnPoints Q e f T V (fun n => signal o e (v n)) := by
  have read (a : Formula) : a.Draw Q e f (fun n => signal o e (v n)) e ↔ a.eval v=true := by
    apply (h.draw_signal ho a v e).trans
    exact ⟨fun eq => h.signal_inj ho eq.symm,fun eq => by rw [eq]; rfl⟩
  have qread (q : Question) :
      (Formula.question q).Draw Q e f (fun n => signal o e (v n)) e ↔
        (Holds V q.1 → Holds V q.2) := by
    apply ((read _).trans (Formula.eval_question v q)).trans
    exact ⟨fun a b => (premise_iff g _).mp (a ((premise_iff g _).mpr b)),
      fun a b => (premise_iff g _).mpr (a ((premise_iff g _).mp b))⟩
  refine ⟨h.pins_signal ho v,?_,fun xs => (read _).trans ((Formula.eval_wires v xs).trans
    (premise_iff g _)),fun r => (read _).trans ((Formula.eval_instruction v r).trans (rule_iff g r)),
    (read _).mpr ((Formula.eval_manual _ _).mpr ?_),qread,
    fun q _ ok => (qread q).mpr (ReplayRules.valid ok V m)⟩
  · intro n
    apply Iff.trans _ (g n)
    exact ⟨fun eq => h.signal_inj ho eq,fun eq => congrArg (signal o e) eq⟩
  · exact fun r hr => (rule_iff g r).mpr (m r hr)

theorem Three.certificate (h : Three Q e f i) (g : SupportedExactly T V)
    (miss : ∀ r, r ∈ T → r.2 ∉ r.1) (b : ∀ n, Truth v n ↔ V n) :
    Certificate Q e f i T V := by
  obtain ⟨o,ho⟩ := h.ground.2.reflection.origin
  exact ⟨h,h.direct,h.idempotent_iff,fun a _ => h.draw_unique a,
    rule_laws,h.forced_rules,h.mixed_metric,fun _ => h.drawn_no_loop,g,g.single miss,fun r hr => ⟨miss r hr,g.models r hr,LocalCheck.single hr⟩,
    h.forced_iff,fun q => ⟨ReplayRules.check_iff T q,h.forced_check T q,proof_iff_check T q⟩,
    _,h.on_points ho b g.models⟩

/-- No conclusion is smuggled in through a bare validity tag. A
certificate gives an actual point proof of each missing conclusion. -/
theorem Certificate.recover (g : Certificate Q e f i T V) (n : Nat) (hv : V n) :
    ∃ xs k, n ∉ xs ∧ Holds V xs ∧ LocalCheck.check T (xs,[n]) [k]=true ∧
      Forced Q e f (Formula.consequence T (xs,[n])) ∧
      Provable (Formula.consequence T (xs,[n])) := by
  obtain ⟨xs,k,miss,hx,ok⟩ := g.oneStep n hv
  exact ⟨xs,k,miss,hx,ok,(g.checker _).2.1.mpr ⟨_,ok⟩,(g.checker _).2.2.mpr ⟨_,ok⟩⟩

#print axioms Certificate
#print axioms Three.on_points
#print axioms Three.certificate
#print axioms Certificate.recover
end Concise.NativeIncidenceDiagram.LocalBook
