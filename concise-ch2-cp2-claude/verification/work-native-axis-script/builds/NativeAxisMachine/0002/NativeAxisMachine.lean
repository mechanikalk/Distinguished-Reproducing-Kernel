import NativeAxisCell

/-! All arguments of the checker, including its table and its script,
are individual points. Each scan is the least predicate closed under
the indicated moves. No external bound on the number of moves occurs. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Axis
open NativeIncidencePlane (Origin Radial Plus Times)
variable {X : Type} {Q : X → X → Prop} {e f i o x y z a b c d u v w t k l : X}

def Tape (Q : X → X → Prop) (e f : X) := Word Q e f (Mark Q e f)
def Instruction (Q : X → X → Prop) (e f r : X) :=
  ∃ xs y, Tape Q e f xs ∧ Cell Q e f xs y r
def Manual (Q : X → X → Prop) (e f : X) := Word Q e f (Instruction Q e f)

/-- Search succeeds if a cell has a matching head, possibly after
discarding a finite prefix. -/
def Hit (Q : X → X → Prop) (e f x xs : X) :=
  ∀ P : X → Prop,
    (∀ a b t, Cell Q e f a b t → EqualSignal Q e f x a e → P t) →
    (∀ a b t, Cell Q e f a b t → P b → P t) → P xs

/-- Every target must be found in the input. -/
def Ready (Q : X → X → Prop) (e f xs ys : X) :=
  ∀ P : X → Prop, (∀ o, Origin Q o → P o) →
    (∀ a b t, Cell Q e f a b t → Hit Q e f a xs → P b → P t) → P ys

/-- Lookup counts skipped instructions by unit steps. -/
def Locate (Q : X → X → Prop) (e f table key row : X) :=
  ∀ P : X → X → Prop,
    (∀ b t o, Cell Q e f row b t → Origin Q o → P t o) →
    (∀ a b t u v, Cell Q e f a b t → Plus Q e f u e v → P b u → P t v) →
    P table key

/-- The script is consumed from the head. Input state grows by one
cell for each successful instruction. -/
def Run (Q : X → X → Prop) (e f table xs keys ys : X) :=
  ∀ P : X → X → Prop, (∀ o, Origin Q o → P ys o) →
    (∀ x k l s r a b z, Cell Q e f k l s → Locate Q e f table k r →
      Cell Q e f a b r → Ready Q e f x a → Cell Q e f b x z →
      P z l → P x s) → P xs keys

def Accept (Q : X → X → Prop) (e f table xs ys keys : X) :=
  ∃ z, Run Q e f table xs keys z ∧ Ready Q e f z ys

def Holds (Q : X → X → Prop) (e f : X) (V : X → Prop) (xs : X) :=
  ∀ x, Hit Q e f x xs → V x

def Models (Q : X → X → Prop) (e f : X) (V : X → Prop) (table : X) :=
  ∀ r a b, Hit Q e f r table → Cell Q e f a b r → Holds Q e f V a → V b

def Entails (Q : X → X → Prop) (e f table xs ys : X) :=
  ∀ V : X → Prop, Models Q e f V table → Holds Q e f V xs → Holds Q e f V ys

end Concise.NativeIncidenceDiagram.LocalBook.Axis
