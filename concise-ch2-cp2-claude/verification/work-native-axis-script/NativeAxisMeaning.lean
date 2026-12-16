import NativeAxisReading
import NativeAxisInternal

/-! A point reading retains the earlier assertions. On the new outputs
it also asserts the unnumbered laws and the exact comparison between
the two checking procedures. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Axis
open NativeIncidencePlane (Origin Radial Plus Times)
variable {X : Type} {Q : X → X → Prop} {e f i o x y z a b c d u v w t k l : X}
open NativeIncidencePlane (Numeral)
open NativeClosureProof (Table Rule)
variable {xs ys p : List Nat} {n m : Nat} {T : Table} {r : Rule}


def Statement (Q : X → X → Prop) (e f i : X) :=
  WithVerification Q e f (fun x => Readable Q e f i x ∧
    ∀ t, Initial Q e f t → (¬ ∃ a, Entry Q e f t a x) → Comparison Q e f)

theorem Statement.read (s : Statement Q e f i x) : Readable Q e f i x := s.1.1

theorem Statement.extra (s : Statement Q e f i x) (g : Initial Q e f t)
    (new : ¬ ∃ a, Entry Q e f t a x) : Internal Q e f ∧ Comparison Q e f :=
  ⟨s.2 t g new,s.1.2 t g new⟩

theorem statement_iff (h : Frame Q e f i) (x : X) :
    Statement Q e f i x ↔ Readable Q e f i x :=
  ⟨Statement.read,fun w => ⟨⟨w,fun _ _ _ => compare h⟩,fun _ _ _ => internal h⟩⟩

theorem statement_lift (h : Frame Q e f i) (x : X) :
    Statement Q e f i x ↔ Lift Q e f (PointCheck.meaning Q e f i) x := by
  apply (statement_iff h x).trans
  constructor
  · intro g
    obtain ⟨n,k⟩ := g.1.numeral
    exact ⟨n,k,g.2 n k⟩
  · rintro ⟨_,k,g⟩
    exact (readable_iff h k).mpr g

theorem statement_at (h : Frame Q e f i) (key : Numeral Q e f n x) :
    Statement Q e f i x ↔ PointCheck.meaning Q e f i n :=
  (statement_iff h x).trans (readable_iff h key)

theorem original_at (h : Frame Q e f i) (key : Numeral Q e f n x) (lt : n<20) :
    Statement Q e f i x ↔ readings Q e f i n :=
  (statement_at h key).trans ((PointCheck.unchanged n).trans (union_initial lt))

theorem checker_at (h : Frame Q e f i) (n : Nat)
    (key : Numeral Q e f (levels Q e f i n).count x) :
    let s := levels Q e f i n
    Statement Q e f i x ↔ s.assertion Q e f i ∧ PointCheck.Verified Q e f s.table ∧
      PointCheck.Criterion Q e f ∧ Internal Q e f ∧ Comparison Q e f := by
  obtain ⟨t,g,_,_⟩ := initial_direct h
  have new : ¬ ∃ a, Entry Q e f t a x := fun old =>
    Nat.not_lt_of_ge (count_lower Q e f i n).1 ((entry_output h (initial_iff.mp g) key).mp old)
  intro s
  constructor
  · intro claim
    obtain ⟨a,b,c⟩ := (PointCheck.certificate_at n).mp ((statement_at h key).mp claim)
    exact ⟨a,b,c,claim.extra g new⟩
  · rintro ⟨a,b,c,_⟩
    exact (statement_at h key).mpr ((PointCheck.certificate_at n).mpr ⟨a,b,c⟩)

theorem supported_iff (h : Frame Q e f i) (g : Initial Q e f t) :
    Support Q e f t (Statement Q e f i) ↔ Pressure Q e f i :=
  (support_congr (statement_lift h)).trans
    ((support_iff h (initial_iff.mp g)).trans PointCheck.fixed_iff)

/-- No inhabitant hypothesis on this implication. A frame alone
suffices to ensure the reading of address fourteen. -/
theorem one_statement (h : Frame Q e f i) : ∃ x, Statement Q e f i x := by
  obtain ⟨hb,p,r,pr,nr⟩ := id h
  obtain ⟨x,g⟩ := (writable_iff (i:=i) ⟨hb,p,r,pr⟩).mpr nr
  exact ⟨x,(statement_iff h x).mpr g⟩

/-- Here the axis is not assumed to distinguish numerals. A single
true address forces the missing condition. The pencil laws, reflection,
projection and exclusion of a box are explicit. -/
def Solution (Q : X → X → Prop) (e f i : X) :=
  Bare Q e f i ∧ (∃ x, Statement Q e f i x) ∧
    ∃ t, Initial Q e f t ∧ Support Q e f t (Statement Q e f i)

theorem Solution.frame (g : Solution Q e f i) : Frame Q e f i := by
  obtain ⟨_,s⟩ := g.2.1
  exact s.read.frame g.1

theorem solution_iff : Solution Q e f i ↔ Pressure Q e f i := by
  constructor
  · intro g
    obtain ⟨t,b,s⟩ := g.2.2
    exact (supported_iff g.frame b).mp s
  · intro p
    have h := from_pressure p
    obtain ⟨t,g,_,_⟩ := initial_direct h
    exact ⟨⟨p.no_box,p.moves,p.reflection,p.projection⟩,one_statement h,t,g,(supported_iff h g).mpr p⟩

theorem solution_projects : Solution Q e f i ↔ Membership Q e f i :=
  solution_iff.trans (pressure_iff.trans membership_iff.symm)

theorem Solution.values (g : Solution Q e f i) :
    ∀ x, Statement Q e f i x ↔ Mark Q e f x := by
  obtain ⟨_,base,s⟩ := g.2.2
  exact (initial_support_iff g.frame base).mp ⟨s,g.2.1⟩

#print axioms statement_lift
#print axioms original_at
#print axioms checker_at
#print axioms solution_iff
#print axioms solution_projects
#print axioms Solution.values
end Concise.NativeIncidenceDiagram.LocalBook.Axis
