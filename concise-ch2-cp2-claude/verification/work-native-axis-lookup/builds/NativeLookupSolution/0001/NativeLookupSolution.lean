import NativeLookupReturn

/-! A single point for the original table with three backward implications
suffices to construct every later checker step and recover all readings.
The final theorem also gives a converse. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Axis
open NativeIncidencePlane (Numeral Origin)
variable {X : Type} {Q : X → X → Prop} {e f i a b x y k t o : X} {n j : Nat}

def CompletedStep (Q : X → X → Prop) (e f i t o a b : X) :=
  let V := Strengthened Q e f i
  Holds Q e f V a ∧ (¬ Hit Q e f b a) ∧
  (∃ r d y k s, Cell Q e f a b r ∧ Cell Q e f r t d ∧
      Manual Q e f d ∧ Models Q e f V d ∧
      Cell Q e f b o y ∧ Cell Q e f k o s ∧ Accept Q e f d a y s ∧
      V b) ∧ Returned Q e f i ∧ Internal Q e f ∧ Comparison Q e f

/-- Extract the strengthened claim by applying soundness to the actual
script and model, then project the reinserted assertions from the claim. -/
theorem fold_by_location (table : Initial Q e f t) (ho : Origin Q o) (n : Nat)
    (p : Pack Q e f (Before (levels Q e f i n).count) a)
    (key : Numeral Q e f (levels Q e f i n).count b)
    (six : Six Q e f i a) : CompletedStep Q e f i t o a b := by
  obtain ⟨bare,ins⟩ := (recover_inputs p).mp six
  have frame := (from_inputs bare n p ins).frame
  obtain ⟨missing,⟨r,d,y,k,s,c,add,m,model,target,script,ok⟩,_⟩ :=
    fold bare table ho n p key ins
  have strong := (same_models d).mpr model
  have truth : Holds Q e f (Strengthened Q e f i) a :=
    fun x hit => (strengthened_iff x).mpr (ins x hit)
  have out := accepted_output frame strong truth target ok
  have absent : ¬ ∃ a, Entry Q e f t a b := fun old =>
    Nat.not_lt_of_ge (count_lower Q e f i n).1 ((entry_output frame (initial_iff.mp table) key).mp old)
  exact ⟨truth,missing,⟨r,d,y,k,s,c,add,m,strong,target,script,ok,out⟩,
    out.2 n key,out.1.extra table absent⟩

theorem all_steps (table : Initial Q e f t) (g : ThreeBack Q e f i t) :
    ∃ o, Origin Q o ∧ ∀ n, ∃ a b, Pack Q e f (Before (levels Q e f i n).count) a ∧
      Numeral Q e f (levels Q e f i n).count b ∧ CompletedStep Q e f i t o a b := by
  have pressure := g.pressure table
  have frame := from_pressure pressure
  obtain ⟨o,ho⟩ := frame.reflection.origin
  refine ⟨o,ho,?_⟩
  intro n
  obtain ⟨a,p⟩ := pack frame (Before (levels Q e f i n).count)
  obtain ⟨b,key⟩ := number frame (levels Q e f i n).count
  exact ⟨a,b,p,key,fold_by_location table ho n p key (pressure_six pressure a)⟩

/-- The converse uses just one certified reading from any verification
stage. It never assumes the simultaneous geometric conditions. -/
theorem one_certificate_iff (n : Nat) :
    (∃ x, Numeral Q e f (levels Q e f i n).count x ∧ Statement Q e f i x) ↔
      ConditionalBook Q e f i := by
  constructor
  · rintro ⟨x,key,v⟩
    exact (((strengthened_iff x).mpr v).2 n key).2.1
  · intro g
    obtain ⟨x,key⟩ := number (from_pressure (conditional_iff.mp g)) (levels Q e f i n).count
    exact ⟨x,key,((strengthened_values g x).mpr (Mark.of_numeral key)).1⟩

theorem recovered_support (table : Initial Q e f t) (g : ThreeBack Q e f i t) :
    let V := Strengthened Q e f i
    RowEquation Q e f i t ∧ Support Q e f t V ∧ (∃ x, V x) ∧
    (∀ o, Origin Q o → ∀ x, V x ↔ Repairs Q e f t V o x) ∧
    ∀ W, Support Q e f t W → (∃ x, W x) → ∀ x, W x ↔ V x := by
  have joint := g.pressure table
  have sol := solution_iff.mpr joint
  have sup := (same_support t).mpr ((supported_iff sol.frame table).mpr joint)
  obtain ⟨x,hx⟩ := sol.2.1
  exact ⟨pressure_rows joint table,sup,⟨x,(strengthened_iff x).mpr hx⟩,
    (internal sol.frame).recover t table _ sup,
    fun _ s ex y => (sol.unique table s ex y).trans (strengthened_iff y).symm⟩

/-- The implications on three rows recover the original equation and
the verification of those implications, at every subsequent address. -/
theorem close_rows (table : Initial Q e f t) :
    ThreeBack Q e f i t ↔
      RowEquation Q e f i t ∧ Membership Q e f i ∧
      Support Q e f t (Strengthened Q e f i) ∧
      ∃ o, Origin Q o ∧ ∀ n, ∃ a b, Pack Q e f (Before (levels Q e f i n).count) a ∧
        Numeral Q e f (levels Q e f i n).count b ∧ CompletedStep Q e f i t o a b :=
  ⟨fun g =>
    let r := recovered_support table g
    ⟨r.1,(verification Q e f i).originals.mp ⟨t,table,g⟩,r.2.1,all_steps table g⟩,
   fun s => s.1.back⟩

#print axioms fold_by_location
#print axioms all_steps
#print axioms one_certificate_iff
#print axioms recovered_support
#print axioms close_rows
end Concise.NativeIncidenceDiagram.LocalBook.Axis
