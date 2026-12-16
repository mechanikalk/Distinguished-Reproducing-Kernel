import NativeProfileIteration

/-! Inserting the justification of the entire family leaves the
interpretation unchanged, even on arbitrary relations. For the geometric
instance the accepted scripts themselves now yield the enriched readings. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Numeral)
open Axis
variable {X : Type} {Q : X → X → Prop} {e f i x a b t o : X} {P : Nat → Prop} {n j : Nat}

theorem family_closed :
    AllDepths Q e f i P n ↔ AllDepths Q e f i P n ∧
      Justified Q e f i (AllDepths Q e f i P) := by
  refine ⟨fun all => ⟨all,?_⟩,And.left⟩
  have first : Preserves Q e f i P := (all.read.2 0).2.1
  exact (depths_iff.mpr first).justified

def Replay (Q : X → X → Prop) (e f i t o a b : X) :=
  let V := Checked Q e f i
  Holds Q e f V a ∧ (¬ Hit Q e f b a) ∧
  (∃ r d y k s, Cell Q e f a b r ∧ Cell Q e f r t d ∧
      Manual Q e f d ∧ Models Q e f V d ∧
      Cell Q e f b o y ∧ Cell Q e f k o s ∧ Accept Q e f d a y s ∧ V b) ∧
  Returned Q e f i ∧ Results Q e f i ∧
  (∀ k, Justified Q e f i (Iterate Q e f i (Claims Q e f i) k)) ∧
  Justified Q e f i (AllDepths Q e f i (Claims Q e f i))

theorem replay (frame : Axis.Frame Q e f i)
    (key : Numeral Q e f (levels Q e f i n).count b)
    (old : CompletedStep Q e f i t o a b) : Replay Q e f i t o a b := by
  obtain ⟨ins,missing,⟨r,d,y,k,s,c,add,m,model,target,script,ok,_⟩,_⟩ := old
  have mdl : Models Q e f (Checked Q e f i) d := (checks Q e f i).2.1 d model
  have truth : Holds Q e f (Checked Q e f i) a := fun x hit => (checked_iff x).mpr (ins x hit)
  have out := accepted_output frame mdl truth target ok
  obtain ⟨ret,res,each⟩ := read_back key out
  exact ⟨truth,missing,⟨r,d,y,k,s,c,add,m,mdl,target,script,ok,out⟩,ret,res,each,
    (family_closed.mp (out.2 n key)).2⟩

theorem all_replays (table : Initial Q e f t) (g : ThreeBack Q e f i t) :
    ∃ o, Origin Q o ∧ ∀ n, ∃ a b, Pack Q e f (Before (levels Q e f i n).count) a ∧
      Numeral Q e f (levels Q e f i n).count b ∧ Replay Q e f i t o a b := by
  obtain ⟨o,ho,steps⟩ := all_steps table g
  refine ⟨o,ho,?_⟩
  intro n
  obtain ⟨a,b,p,key,old⟩ := steps n
  exact ⟨a,b,p,key,replay (from_pressure (g.pressure table)) key old⟩

theorem fold_back (table : Initial Q e f t) :
    let V := Checked Q e f i
    ThreeBack Q e f i t ↔
      Membership Q e f i ∧ Support Q e f t V ∧ (∃ x, V x) ∧
      (∀ o, Origin Q o → ∀ x, V x ↔ Axis.Repairs Q e f t V o x) ∧
      (∀ W, Support Q e f t W → (∃ x, W x) → ∀ x, W x ↔ V x) ∧
      ∃ o, Origin Q o ∧ ∀ n, ∃ a b, Pack Q e f (Before (levels Q e f i n).count) a ∧
        Numeral Q e f (levels Q e f i n).count b ∧ Replay Q e f i t o a b := by
  constructor
  · intro g
    obtain ⟨_,sup,⟨x,hx⟩,_,one⟩ := recovered_support table g
    have support : Support Q e f t (Checked Q e f i) := (support_congr checked_iff).mpr sup
    exact ⟨(verification Q e f i).originals.mp ⟨t,table,g⟩,support,⟨x,(checked_iff x).mpr hx⟩,
      (internal (from_pressure (g.pressure table))).recover t table _ support,
      fun W s ex y => (one W s ex y).trans (checked_iff y).symm,all_replays table g⟩
  · rintro ⟨_,_,_,_,_,_,_,stages⟩
    obtain ⟨_,_,_,_,_,_,_,ret,_⟩ := stages 0
    exact (ret.2.2 t table).back

#print axioms family_closed
#print axioms replay
#print axioms all_replays
#print axioms fold_back
end Concise.NativeIncidenceDiagram.LocalBook.Profile
