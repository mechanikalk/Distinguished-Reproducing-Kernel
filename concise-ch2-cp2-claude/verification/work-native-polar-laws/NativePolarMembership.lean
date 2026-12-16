import NativePolarNames
import NativePolarRelational

/-! Retain the old addresses and append three new statements.
Each new proof instruction reads only older geometric statements.
The exact support equation and single deletion tests therefore
continue to describe the same marked geometries. -/
set_option genInjectivity false
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000
namespace Concise.NativeIncidenceDiagram.LocalBook
open NativeClosureProof (Table Rule Interpretation Holds Models)
variable {X : Type} {Q : X → X → Prop} {e f i : X}

def extra : Table := [([1,2,3,4,5,6,14],17),([1,2,3,4,5],18),([1,2,3,4,5,6,14],19)]

def extended : Table := rules ++ extra

def readings (Q : X → X → Prop) (e f i : X) : Interpretation := fun n =>
  if n<17 then meaning Q e f i n else
  if n=17 then FiniteReadings Q e f ∧ RelationalOperators Q e f else
  if n=18 then RadialExtensionality Q e else
  if n=19 then RowRepresentation Q e f else False

def Membership (Q : X → X → Prop) (e f i : X) :=
  ∀ n, readings Q e f i n ↔ ∃ r, r ∈ extended ∧ r.2=n ∧ Holds (readings Q e f i) r.1

private theorem sides {a : Rule} {xs ys : Table} (h : a ∈ xs ++ ys) :
    a ∈ xs ∨ a ∈ ys := by
  induction xs with
  | nil => exact .inr h
  | cons b xs ih =>
    cases h with
    | head => exact .inl (.head _)
    | tail _ t => exact (ih t).elim (fun e => .inl (.tail _ e)) Or.inr

private theorem old_bounds {r : Rule} (hr : r ∈ rules) :
    r.2<17 ∧ ∀ n, n ∈ r.1 → n<17 := by
  have lt (ns : List Nat) (h : (ns.all fun n => decide (n<17))=true) :
      ∀ n, n ∈ ns → n<17 := by
    induction ns with
    | nil => intro n hn; cases hn
    | cons j js ih =>
      change (decide (j<17) && js.all fun n => decide (n<17))=true at h
      cases d : decide (j<17) with
      | false => rw [d] at h; exact False.elim (Bool.noConfusion h)
      | true =>
        rw [d] at h
        intro n hn
        cases hn with
        | head => exact of_decide_eq_true d
        | tail _ t => exact ih h n t
  unfold rules at hr
  repeat' (cases hr <;> first | exact ⟨by decide,lt _ rfl⟩ | rename_i hr)

theorem extended_proper (r : Rule) (hr : r ∈ extended) : r.2 ∉ r.1 := by
  rcases sides hr with h|h
  · exact proper r h
  · unfold extra at h
    have absent (xs : List Nat) (n : Nat) (g : LocalCheck.present n xs=false) : n ∉ xs :=
      fun t => Bool.noConfusion (g.symm.trans (LocalCheck.present_iff.mpr t))
    repeat' (cases h <;> first | exact absent _ _ rfl | rename_i h)

theorem old_reading {n : Nat} (hn : n<17) :
    readings Q e f i n ↔ meaning Q e f i n := by
  unfold readings
  rw [if_pos hn]

private theorem lift_old (n : Nat) (hv : meaning Q e f i n) : readings Q e f i n :=
  (old_reading (outside n hv)).mpr hv

private theorem extra_proofs (Q : X → X → Prop) (e f i : X) :
    Models (readings Q e f i) extra := by
  intro a ha
  have get (xs) (h : Holds (readings Q e f i) xs) (n) (hn : n ∈ xs) (lt : n < 17) :=
    (old_reading lt).mp (h n hn)
  have moves (xs) (h : Holds (readings Q e f i) xs)
      (g : 1 ∈ xs) (d : 2 ∈ xs) (m : 3 ∈ xs) (s : 4 ∈ xs) : PencilMoves Q e f :=
    ⟨get xs h 1 g (by decide),get xs h 2 d (by decide),get xs h 3 m (by decide),
      get xs h 4 s (by decide)⟩
  have pm (xs : List Nat) (h : Holds (readings Q e f i) (1::2::3::4::5::xs)) :=
    moves _ h (.head _) (.tail _ (.head _)) (.tail _ (.tail _ (.head _)))
      (.tail _ (.tail _ (.tail _ (.head _))))
  have geo (h : Holds (readings Q e f i) [1,2,3,4,5,6,14]) :
      PencilMoves Q e f ∧ Reflection Q e f i ∧ Projection Q e f ∧ ¬ Box Q :=
    ⟨pm _ h,get _ h 5 (LocalCheck.present_iff.mp rfl) (by decide),
      get _ h 6 (LocalCheck.present_iff.mp rfl) (by decide),
      get _ h 14 (LocalCheck.present_iff.mp rfl) (by decide)⟩
  unfold extra at ha
  rcases ha with _|⟨_,ha⟩
  · intro h
    obtain ⟨p,r,s,b⟩ := geo h
    exact And.intro (p.finite_readings r s) (p.relational_operators r s b)
  rcases ha with _|⟨_,ha⟩
  · intro h
    exact (pm [] h).radial_extensionality (i:=i) (get _ h 5 (LocalCheck.present_iff.mp rfl) (by decide))
  rcases ha with _|⟨_,ha⟩
  · intro h
    obtain ⟨p,r,s,b⟩ := geo h
    exact p.row_representation r s b
  · cases ha

theorem Three.membership (h : Three Q e f i) : Membership Q e f i := by
  have support := three_equation.mp h
  have first : Holds (readings Q e f i) [1,2,3,4,5,6,14] := by
    intro n hn
    apply lift_old
    apply (h.full n).mpr
    repeat' (cases hn <;> first | decide | rename_i hn)
  have second : Holds (readings Q e f i) [1,2,3,4,5] := by
    intro n hn
    apply lift_old
    apply (h.full n).mpr
    repeat' (cases hn <;> first | decide | rename_i hn)
  intro n
  constructor
  · intro hn
    by_cases a : n<17
    · obtain ⟨r,hr,eq,hp⟩ := (support n).mp ((old_reading a).mp hn)
      exact ⟨r,List.mem_append_left _ hr,eq,fun j hj => lift_old j (hp j hj)⟩
    unfold readings at hn
    rw [if_neg a] at hn
    split at hn
    · exact ⟨_,List.mem_append_right rules (show ([1,2,3,4,5,6,14],17) ∈ extra from .head _),
        (by exact Eq.symm (by assumption)),first⟩
    split at hn
    · exact ⟨_,List.mem_append_right rules (show ([1,2,3,4,5],18) ∈ extra from .tail _ (.head _)),
        (by exact Eq.symm (by assumption)),second⟩
    split at hn
    · exact ⟨_,List.mem_append_right rules (show ([1,2,3,4,5,6,14],19) ∈ extra from
        .tail _ (.tail _ (.head _))),(by exact Eq.symm (by assumption)),first⟩
    · exact False.elim hn
  · rintro ⟨r,hr,rfl,hp⟩
    rcases sides hr with g|g
    · exact lift_old _ ((h.full _).mpr (old_bounds g).1)
    · exact extra_proofs Q e f i r g hp

private theorem restrict_supported (h : LocalCheck.Supported extended (readings Q e f i)) :
    Three Q e f i := by
  apply three_iff.mpr
  apply (LocalCheck.single_iff proper).mpr
  intro n hn
  obtain ⟨r,hr,rfl,hp⟩ := h n (lift_old n hn)
  rcases sides hr with g|g
  · exact ⟨r,g,rfl,fun m hm => (old_reading ((old_bounds g).2 m hm)).mp (hp m hm)⟩
  · have lt := outside _ hn
    unfold extra at g
    have large : 17 ≤ r.2 := by repeat' (cases g <;> first | decide | rename_i g)
    exact False.elim (Nat.not_lt_of_ge large lt)

theorem membership_iff : Membership Q e f i ↔ Three Q e f i :=
  ⟨fun h => restrict_supported (fun n => (h n).mp),Three.membership⟩

theorem single_iff_three : LocalCheck.Single extended (readings Q e f i) ↔ Three Q e f i :=
  (LocalCheck.single_iff extended_proper).trans
    ⟨restrict_supported,fun h n => (h.membership n).mp⟩

theorem Three.members (h : Three Q e f i) :
    FiniteReadings Q e f ∧ RelationalOperators Q e f ∧ RadialExtensionality Q e ∧
    RowRepresentation Q e f := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  exact ⟨p.finite_readings r s,p.relational_operators r s h.no_box,
    p.radial_extensionality r,p.row_representation r s h.no_box⟩

theorem Three.twenty (h : Three Q e f i) (n : Nat) : readings Q e f i n ↔ n<20 := by
  constructor
  · intro hn
    unfold readings at hn
    split at hn
    · exact Nat.lt_trans (by assumption : n<17) (by decide)
    split at hn
    · subst n; decide
    split at hn
    · subst n; decide
    split at hn
    · subst n; decide
    · exact False.elim hn
  · intro hn
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hn) with eq|lt
    · subst n; exact h.members.2.2.2
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with eq|lt
    · subst n; exact h.members.2.2.1
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with eq|lt
    · subst n; exact And.intro h.members.1 h.members.2.1
    · exact lift_old n ((h.full n).mpr lt)

theorem twenty_iff : (∀ n, readings Q e f i n ↔ n<20) ↔ Three Q e f i := by
  refine ⟨fun h => three_iff.mpr (repairs_full.mpr (fun n => ⟨outside n,fun hn => ?_⟩)),Three.twenty⟩
  exact (old_reading hn).mp ((h n).mpr (Nat.lt_trans hn (by decide)))

#print axioms Three.twenty
#print axioms twenty_iff
#print axioms extended_proper
#print axioms extra_proofs
#print axioms Three.membership
#print axioms membership_iff
#print axioms single_iff_three
#print axioms Three.members
end Concise.NativeIncidenceDiagram.LocalBook
