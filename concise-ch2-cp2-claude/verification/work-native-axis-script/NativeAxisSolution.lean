import NativeAxisMeaning

/-! Recover a certificate from an actual point encoding of its earlier
premises. No solution hypothesis, no uniqueness of the checker and no
separate nonreturn assumption enter this implication. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Axis
open NativeIncidencePlane (Origin Radial Plus Times)
variable {X : Type} {Q : X → X → Prop} {e f i o x y z a b c d u v w t k l : X}
open NativeIncidencePlane (Numeral)
open NativeClosureProof (Table Rule)
variable {xs ys p : List Nat} {n m : Nat} {T : Table} {r : Rule}

theorem Solution.repairs (g : Solution Q e f i) (base : Initial Q e f t) (ho : Origin Q o) :
    ∀ b, Statement Q e f i b ↔ Repairs Q e f t (Statement Q e f i) o b :=
  (internal g.frame).recover t base _ ((supported_iff g.frame base).mpr (solution_iff.mp g)) o ho

theorem Solution.replay (g : Solution Q e f i) (base : Initial Q e f t) (ho : Origin Q o)
    (addr : Mark Q e f x) : Repairs Q e f t (Statement Q e f i) o x :=
  (g.repairs base ho x).mp ((g.values x).mpr addr)

theorem Solution.unique (g : Solution Q e f i) (base : Initial Q e f t) {V : X → Prop}
    (sup : Support Q e f t V) (v : ∃ x, V x) : ∀ x, V x ↔ Statement Q e f i x :=
  fun x => ((initial_support_iff g.frame base).mp ⟨sup,v⟩ x).trans (g.values x).symm

/-- A prior list of positive length supplies at least one compatible
reading. This suffices even before establishing unique decoding. -/
theorem prior_frame (bare : Bare Q e f i) (p : Pack Q e f (n::xs) a)
    (ins : Holds Q e f (Statement Q e f i) a) : Frame Q e f i := by
  cases p with
  | @push _ _ x _ _ _ _ c =>
    have test := (equal_high bare.moves bare.reflection bare.projection c.1.radial c.1.radial).mpr rfl
    have first : Hit Q e f x a := fun _ found _ => found _ _ _ c test
    exact (ins x first).read.frame bare

/-- The preceding addresses suffice jointly for the original
conditions. No assertion about the checker is needed as an input
at the first extension. -/
theorem from_inputs (bare : Bare Q e f i) (n : Nat)
    (p : Pack Q e f (Before (levels Q e f i n).count) a)
    (ins : Holds Q e f (Statement Q e f i) a) : Solution Q e f i := by
  have frame : Frame Q e f i := by
    have lt := (count_lower Q e f i n).2
    generalize (levels Q e f i n).count = m at p lt
    cases m with
    | zero => exact False.elim (Nat.not_lt_zero _ lt)
    | succ k => exact prior_frame bare (n:=k) (xs:=Before k) p ins
  have earlier := (holds_iff frame p (V:=PointCheck.meaning Q e f i)).mp
    (fun x seen => (statement_lift frame x).mp (ins x seen))
  have three : Three Q e f i :=
    (adequate Q e f i n).full.mpr (fun j lt =>
      (union_agree lt).mp ((PointCheck.unchanged j).mp (earlier j (before_iff.mpr lt))))
  exact solution_iff.mpr (pressure_iff.mpr three)

/-- The exact conditional strength of the inputs to a verifier step. -/
theorem inputs_iff (bare : Bare Q e f i) (n : Nat)
    (p : Pack Q e f (Before (levels Q e f i n).count) a) :
    Holds Q e f (Statement Q e f i) a ↔ Pressure Q e f i :=
  ⟨fun ins => solution_iff.mp (from_inputs bare n p ins),fun joint x hit =>
    let sol := solution_iff.mpr joint
    (sol.values x).mpr (hit_mark sol.frame hit)⟩

theorem fold (bare : Bare Q e f i) (base : Initial Q e f t) (ho : Origin Q o) (n : Nat)
    (p : Pack Q e f (Before (levels Q e f i n).count) a)
    (key : Numeral Q e f (levels Q e f i n).count b)
    (ins : Holds Q e f (Statement Q e f i) a) :
    (¬ Hit Q e f b a) ∧
    (∃ r d y k s, Cell Q e f a b r ∧ Cell Q e f r t d ∧
      Manual Q e f d ∧ Models Q e f (Statement Q e f i) d ∧
      Cell Q e f b o y ∧ Cell Q e f k o s ∧ Accept Q e f d a y s) ∧
    Statement Q e f i b ∧ Internal Q e f ∧ Comparison Q e f := by
  have sol := from_inputs bare n p ins
  have h := sol.frame
  have new : ¬ ∃ x, Entry Q e f t x b := fun old =>
    Nat.not_lt_of_ge (count_lower Q e f i n).1 ((entry_output h (initial_iff.mp base) key).mp old)
  have pre := (prefix_iff h).mpr ⟨_,key,p⟩
  obtain ⟨_,root⟩ := initial_rooted h base
  have sup := (supported_iff h base).mpr (solution_iff.mp sol)
  obtain ⟨d,which,m,model,g⟩ := supported_table h root.manual sup
    (show RuleAt Q e f t a b from .inr ⟨new,pre⟩)
  obtain ⟨r,row,added⟩ := which.resolve_left (fun eq => new ⟨a,eq ▸ g⟩)
  obtain ⟨y,k,s,target,script,ok⟩ := local_repair h m g ho
  have proved := accepted_output h model ins target ok
  exact ⟨prefix_missing h pre,⟨r,d,y,k,s,row,added,m,model,target,script,ok⟩,proved,
    proved.extra base new⟩

theorem feedback (g : Solution Q e f i) :
    Internal Q e f ∧ Comparison Q e f ∧ Membership Q e f i ∧
    ∀ t, Initial Q e f t → Support Q e f t (Statement Q e f i) ∧
      (∀ o, Origin Q o → ∀ b, Mark Q e f b → Repairs Q e f t (Statement Q e f i) o b) ∧
      ∀ V, Support Q e f t V → (∃ x, V x) → ∀ x, V x ↔ Statement Q e f i x :=
  ⟨internal g.frame,compare g.frame,solution_projects.mp g,fun _ base =>
    ⟨(supported_iff g.frame base).mpr (solution_iff.mp g),
      fun _ ho _ => g.replay base ho,fun _ => g.unique base⟩⟩

#print axioms Solution.repairs
#print axioms Solution.unique
#print axioms prior_frame
#print axioms inputs_iff
#print axioms fold
#print axioms feedback
end Concise.NativeIncidenceDiagram.LocalBook.Axis
