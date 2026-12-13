import JointSelection
import Group

/-!
The state is only a presentation. Its table, the column sums of that table,
and the corresponding law can be computed at the successor without being
stored in the presentation. We check this readout against a separate update
which feeds the actual rule and mass outputs back at the next step.
-/
set_option genInjectivity false
namespace Concise.NativeIncidenceDiagram.SymmetryTest.Six
open Joint

/-- A concrete decoder for the selected six-site example. Its validity is
checked below against the unique joint solution with one negative per row. -/
def recover (s : State) : Data Pt :=
  let H := read s
  weighted sites H (fun x => (sites.map (fun z => H z x)).sum)

theorem recovered {s : State} (h : admitted s) : recover s = canonical K := by
  unfold recover
  rw [read_eq h]
  have sums : (fun x => (sites.map (fun z => K z x)).sum) = fun _ => 1 := by
    funext x
    rcases x with ⟨s,i⟩
    cases s <;> cases i <;> decide +kernel
  exact congrArg (weighted sites K) sums

theorem recovered_iff {s : State} (h : admitted s) (D : Data Pt) :
    JointSolution D ∧ D.k = read s ↔ D = recover s := by
  rw [read_eq h,recovered h]
  constructor
  · rintro ⟨sol,eq⟩
    exact (selected_joint D).mp ⟨sol,eq.symm ▸ (show SingleNegative K from fun x =>
      ⟨turn x,generated x⟩)⟩
  · rintro rfl
    exact ⟨solution,rfl⟩

/-- The step uses the entering table to move and recomputes K from the
new sites. The rule and mass components are the incoming ones when
'rebuild' is called. No replacement product, measure or scale is supplied. -/
def step (p : Data Pt × State) : Data Pt × State :=
  let t := fun x => p.2 (seek p.1.k x)
  (rebuild { p.1 with k := read t }, t)

theorem feedback {s : State} (h : admitted s) :
    step (recover s,s) = (recover (advance s),advance s) := by
  change (rebuild {recover s with k := read (advance s)},advance s) = _
  rw [recovered h,recovered (closed h),read_eq (closed h)]
  exact congrArg (fun D => (D,advance s)) solution.2.2.2.2

theorem return_at_successor {s : State} (h : admitted s) :
    step (recover s,s) = (recover s,advance s) ∧
    recover (advance s) = recover s ∧
    step (recover s,advance s) = (recover s,s) := by
  have eq := (recovered (closed h)).trans (recovered h).symm
  refine ⟨(feedback h).trans (congrArg (fun D => (D,advance s)) eq),eq,?_⟩
  have prev := feedback (closed h)
  rw [eq, back h] at prev
  exact prev

/-- The old scalar event is the projection of this very same step. -/
theorem projects {s : State} (h : admitted s) :
    let out := step (recover s,s)
    (out.1.k,out.2) = action s := by
  rw [exact_return h]
  simp only [feedback h,recovered (closed h)]
  rfl

/-- Feed the output pair untouched into every subsequent event. -/
def run (p : Data Pt × State) : Nat → Data Pt × State
  | 0 => p
  | n+1 => step (run p n)

theorem every_step {s : State} (h : admitted s) (n : Nat) :
    let out := run (recover s,s) n
    admitted out.2 ∧ out.1 = recover s ∧ recover out.2 = out.1 ∧
    (step out).1 = out.1 ∧ (step out).2 ≠ out.2 ∧
    step (step out) = out := by
  have reachable (k : Nat) : ∃ t : State, admitted t ∧ recover t = recover s ∧
      run (recover s,s) k = (recover t,t) := by
    induction k with
    | zero => exact ⟨s,h,rfl,rfl⟩
    | succ k ih =>
      obtain ⟨t,ht,same,eq⟩ := ih
      exact ⟨advance t,closed ht,(return_at_successor ht).2.1.trans same,
        (congrArg step eq).trans (feedback ht)⟩
  obtain ⟨t,ht,same,eq⟩ := reachable n
  rw [eq]
  obtain ⟨ret,_,prev⟩ := return_at_successor ht
  refine ⟨ht,same,rfl,?_,?_,(congrArg step ret).trans prev⟩
  · rw [ret]
  · rw [ret]
    exact changes ht

/-- A relabeling preserves the full returned data exactly when it is a
symmetry of the primitive relations. All A,B are tested, including ones
that are not invariant themselves. -/
theorem joint_symmetry {s : State} (h : admitted s) {g : Pt → Pt} (p : Perm g) :
    let D := recover s
    AllRelations law g ↔ Preserves D.k g ∧
      (∀ x, D.mass (g x) = D.mass x) ∧
      ∀ A B, pull g (D.rule A B) = D.rule (pull g A) (pull g B) := by
  rw [recovered h]
  exact ⟨fun a => ⟨(datum.complete p).mp a,fun _ => rfl,
    natural_product enumeration p (fun _ => 1) (fun _ => rfl)⟩,
    fun a => (datum.complete p).mpr a.1⟩

theorem history_obstruction (n : Nat) :
    let out := run (recover id,id) n
    admitted out.2 ∧ JointSolution out.1 ∧ recover out.2 = out.1 ∧
      (step out).1 = out.1 ∧ (step out).2 ≠ out.2 ∧ step (step out) = out ∧
      ∀ e f i, ¬ LocalBook.Pressure (zeros out.1.k) e f i := by
  obtain ⟨adm,eq,readout,ret,diff,backward⟩ := every_step start n
  have sol : JointSolution (run (recover id,id) n).1 := by
    rw [eq,recovered start]
    exact solution
  exact ⟨adm,sol,readout,ret,diff,backward,joint_obstruction sol⟩

#print axioms recovered
#print axioms recovered_iff
#print axioms feedback
#print axioms return_at_successor
#print axioms projects
#print axioms every_step
#print axioms joint_symmetry
#print axioms history_obstruction
end Concise.NativeIncidenceDiagram.SymmetryTest.Six
