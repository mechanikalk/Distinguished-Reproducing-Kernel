import NativeAxisArithmetic
import NativeAxisObservation
import NativeAxisSeed
import NativeAxisLocal

/-! These claims are expressed over points, predicates on points and
the incidence operations. No comparison with the numbered machines
enters the proof of the laws. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Axis
open NativeIncidencePlane (Origin Radial Plus Times)
variable {X : Type} {Q : X → X → Prop} {e f i o x y z a b c d u v w t k l : X}

structure Bare (Q : X → X → Prop) (e f i : X) : Prop where
  no_box : ¬ Box Q
  moves : PencilMoves Q e f
  reflection : Reflection Q e f i
  projection : Projection Q e f

def UniqueMachine (Q : X → X → Prop) (e f : X) :=
  ∀ M N, Machine.System Q e f M → Machine.System Q e f N → Machine.Agrees M N

theorem boundary (g : Bare Q e f i) (ho : Origin Q o) :
    (UniqueMachine Q e f ↔ NoReturn Q e f) ∧
    (UniqueMachine Q e f ↔ PointRecursion Q e f) ∧
    (UniqueMachine Q e f ↔ ¬ Accept Q e f o o e o) ∧
    (UniqueMachine Q e f ↔ ∀ x, Locate Q e f e o x → x=o) ∧
    (UniqueMachine Q e f ↔ ∀ t, ¬ Machine.Endless Q e f t) ∧
    (UniqueMachine Q e f ↔ ∀ x y o, Cell Q e f x y o → ¬ Origin Q o) := by
  obtain ⟨hb,p,r,pr⟩ := g
  have u := Machine.uniqueness_iff p r pr hb
  exact ⟨u,u.trans (no_return_iff_recursion p r pr hb),u.trans (blank_iff p r pr hb ho).symm,
    u.trans (lookup_probe_iff p r pr hb ho).symm,u.trans (Machine.termination_iff p r pr hb).symm,
    u.trans (no_return_iff_cells p r pr hb)⟩

def Repairs (Q : X → X → Prop) (e f t : X) (V : X → Prop) (o b : X) :=
  ∃ a d y k s, RuleAt Q e f t a b ∧ Holds Q e f V a ∧ ¬ Hit Q e f b a ∧
    (d=t ∨ ∃ r, Cell Q e f a b r ∧ Cell Q e f r t d) ∧
    Manual Q e f d ∧ Models Q e f V d ∧ Entry Q e f d a b ∧
    Cell Q e f b o y ∧ Cell Q e f k o s ∧ Accept Q e f d a y s

theorem Repairs.conclusion {V : X → Prop} (g : Repairs Q e f t V o b)
    (h : Frame Q e f i) (ho : Origin Q o) : V b := by
  obtain ⟨_,_,_,_,_,_,ins,_,_,_,model,_,target,_,ok⟩ := g
  exact accepted_output h model ins target ok

structure Laws (Q : X → X → Prop) (e f : X) : Prop where
  induction : ∀ (P : X → Prop),
    (∀ a, Mark Q e f a → (∀ b, Mark Q e f b → Earlier Q e f b a → P b) → P a) →
    ∀ x, Mark Q e f x → P x
  recursion : PointRecursion Q e f
  arithmetic : ∀ o, Origin Q o → ∀ A M, Arithmetic Q e f o A M ↔
    ∀ a, Mark Q e f a → ∀ x z, (A a x z ↔ MarkPlus Q e f a x z) ∧
      (M a x z ↔ MarkTimes Q e f a x z)
  power : ∀ b x, Radial Q e b → Mark Q e f x →
    ∃ z, Radial Q e z ∧ MarkPower Q e f b x z ∧ ∀ w, MarkPower Q e f b x w → w=z
  equality : ∀ x y, Radial Q e x → Radial Q e y →
    (EqualSignal Q e f x y e ↔ x=y) ∧ (EqualSignal Q e f x y e ↔ SameRow Q x y)
  words : ∀ (A : X → Prop), ∃ V, WordEquation Q e f A V ∧ (∃ z, V z) ∧
    ∀ W, WordEquation Q e f A W → ∀ z, W z ↔ V z
  pairing : ∀ x y a b z, Cell Q e f x y z → Cell Q e f a b z → x=a ∧ y=b
  descent : ∀ t, ¬ Machine.Endless Q e f t
  existsMachine : Machine.System Q e f (Machine.canonical Q e f)
  unique : UniqueMachine Q e f
  blank : ∀ o, Origin Q o → ¬ Accept Q e f o o e o
  logic : ∀ t x y, Manual Q e f t → Tape Q e f x → Tape Q e f y →
    ((∃ k, Accept Q e f t x y k) ↔ Entails Q e f t x y)
  seed : ∃ t, Initial Q e f t ∧ Manual Q e f t ∧ ∀ s, Initial Q e f s → s=t
  repair : ∀ t V o b, Manual Q e f t → (∀ a z, Entry Q e f t a z → ¬ Hit Q e f z a) →
    Support Q e f t V → Origin Q o → (V b ↔ Repairs Q e f t V o b)

theorem laws (h : Frame Q e f i) : Laws Q e f := by
  obtain ⟨hb,p,r,pr,fr⟩ := id h
  exact ⟨fun P step _ m => m.strong h P step,(no_return_iff_recursion p r pr hb).mp fr,
    fun _ ho _ _ => arithmetic_iff p r pr ho,fun _ _ b x => MarkPower.value h b x,
    fun _ _ x y => ⟨equal_high p r pr x y,equal_row_iff p r pr x y⟩,
    word_fixed h,fun _ _ _ _ _ => cell_injective h,Machine.no_endless h,
    Machine.canonical_system Q e f,fun _ _ => Machine.unique h,
    fun _ ho => (blank_iff p r pr hb ho).mpr fr,fun _ _ _ => intrinsic h,initial_direct h,
    fun _ _ _ _ m proper s ho => ⟨support_repair h m proper s ho,fun a => a.conclusion h ho⟩⟩

theorem frame_iff (g : Bare Q e f i) : Frame Q e f i ↔ Laws Q e f :=
  ⟨laws, fun a => ⟨g.no_box,g.moves,g.reflection,g.projection,
    (Machine.uniqueness_iff g.moves g.reflection g.projection g.no_box).mp a.unique⟩⟩

#print axioms boundary
#print axioms laws
#print axioms frame_iff
end Concise.NativeIncidenceDiagram.LocalBook.Axis
