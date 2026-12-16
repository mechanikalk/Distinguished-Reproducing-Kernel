import NativePositiveCompile

/-! A sequent says that a collection of wire settings and signed
requests cannot all hold. Each rule has a corresponding NAND formula.
For branching, conjunction of the two child sequents implies the
parent, and the parent implies both children. The comparison with
finite conflict trees also covers arbitrary lists of pending requests. -/
set_option genInjectivity false
set_option maxHeartbeats 2600000
namespace Concise.NativeIncidenceDiagram.LocalBook

namespace Formula

def wiresOff : List Nat → Formula
  | [] => unit
  | n::ns => (.atom n : Formula).flip.both (wiresOff ns)

def requests : List Demand → Formula
  | [] => unit
  | .on p::s => p.both (requests s)
  | .off p::s => p.flip.both (requests s)

def sequent (t f : List Nat) (s : List Demand) :=
  ((wiresOn t).both ((wiresOff f).both (requests s))).flip

def exchange (a b : Formula) := (a.imply b).both (b.imply a)

variable (v : Nat → Bool)

theorem eval_negative (p : Formula) : p.flip.eval v=true ↔ p.eval v=false := by
  rw [eval_flip]
  cases p.eval v <;> decide

theorem eval_wiresOff (ns : List Nat) :
    (wiresOff ns).eval v=true ↔ ∀ n, n ∈ ns → v n=false := by
  induction ns with
  | nil => exact ⟨(fun _ _ m => nomatch m),fun _ => eval_unit v⟩
  | cons k xs ih =>
    apply (eval_both v (.atom k : Formula).flip (wiresOff xs)).trans
    constructor
    · rintro ⟨a,b⟩ n hn
      cases hn with
      | head => exact (eval_negative v _).mp a
      | tail _ m => exact ih.mp b _ m
    · intro g
      exact ⟨(eval_negative v _).mpr (g _ (.head _)),ih.mpr (fun _ m => g _ (.tail _ m))⟩

theorem eval_requests (s : List Demand) :
    (requests s).eval v=true ↔ Conflict.Meets v s := by
  induction s with
  | nil => exact ⟨fun _ => True.intro,fun _ => eval_unit v⟩
  | cons d s ih =>
    cases d with
    | on p => exact (eval_both v p (requests s)).trans (and_congr Iff.rfl ih)
    | off p => exact (eval_both v p.flip (requests s)).trans (and_congr (eval_negative v p) ih)

theorem eval_sequent (t f : List Nat) (s : List Demand) :
    (sequent t f s).eval v=true ↔ (Conflict.Matches v t f → Conflict.Meets v s → False) := by
  let a := (wiresOn t).both ((wiresOff f).both (requests s))
  have all : a.eval v=true ↔ Conflict.Matches v t f ∧ Conflict.Meets v s := by
    apply (eval_both v _ _).trans
    constructor
    · rintro ⟨hi,hrest⟩
      obtain ⟨lo,r⟩ := (eval_both v _ _).mp hrest
      exact ⟨⟨(eval_wires v _).mp hi,(eval_wiresOff v _).mp lo⟩,(eval_requests v _).mp r⟩
    · rintro ⟨⟨hi,lo⟩,r⟩
      exact ⟨(eval_wires v _).mpr hi,(eval_both v _ _).mpr
        ⟨(eval_wiresOff v _).mpr lo,(eval_requests v _).mpr r⟩⟩
  apply (eval_negative v a).trans
  constructor
  · exact fun h m r => Bool.noConfusion (h.symm.trans (all.mpr ⟨m,r⟩))
  · intro deny
    cases k : a.eval v with
    | false => rfl
    | true => exact False.elim (deny (all.mp k).1 (all.mp k).2)

theorem eval_exchange (a b : Formula) :
    (a.exchange b).eval v=true ↔ (a.eval v=true ↔ b.eval v=true) := by
  apply (eval_both v _ _).trans
  exact ⟨fun ⟨g,h⟩ => ⟨(eval_imply v _ _).mp g,(eval_imply v _ _).mp h⟩,
    fun eq => ⟨(eval_imply v _ _).mpr eq.mp,(eval_imply v _ _).mpr eq.mpr⟩⟩

end Formula

open Formula (sequent exchange)
open Conflict (Matches Meets)

inductive SequentRule : Formula → Prop where
  | wire {t f : List Nat} {n : Nat} :
      n ∈ t → n ∈ f → SequentRule (sequent t f [])
  | on_atom (t f : List Nat) (n : Nat) (s : List Demand) :
      SequentRule (exchange (sequent (n::t) f s) (sequent t f (.on (.atom n)::s)))
  | off_atom (t f : List Nat) (n : Nat) (s : List Demand) :
      SequentRule (exchange (sequent t (n::f) s) (sequent t f (.off (.atom n)::s)))
  | on_nand (t f : List Nat) (p q : Formula) (s : List Demand) :
      SequentRule (exchange ((sequent t f (.off p::s)).both (sequent t f (.off q::s)))
        (sequent t f (.on (.nand p q)::s)))
  | off_nand (t f : List Nat) (p q : Formula) (s : List Demand) :
      SequentRule (exchange (sequent t f (.on p::.on q::s))
        (sequent t f (.off (.nand p q)::s)))

theorem sequent_iff (t f : List Nat) (s : List Demand) :
    Provable (sequent t f s) ↔ Conflict t f s := by
  apply (proof_iff _).trans
  constructor
  · intro h
    rcases Conflict.resolve s t f with k|⟨v,m,r⟩
    · exact k
    · exact False.elim ((Formula.eval_sequent v t f s).mp (h v) m r)
  · exact fun k v => (Formula.eval_sequent v t f s).mpr (k.sound v)

private theorem push_wire {v : Nat → Bool} {n : Nat} {t : List Nat} {b : Bool}
    (g : v n=b) (h : ∀ j, j ∈ t → v j=b) : ∀ j, j ∈ n::t → v j=b := by
  intro j hj
  cases hj with
  | head => exact g
  | tail _ m => exact h j m

private theorem compare (v : Nat → Bool) {p q : Formula} {S T : Prop}
    (a : p.eval v=true ↔ S) (b : q.eval v=true ↔ T) (eq : S ↔ T) :
    (exchange p q).eval v=true :=
  (Formula.eval_exchange v _ _).mpr (a.trans (eq.trans b.symm))

theorem rule_provable {a : Formula} (r : SequentRule a) : Provable a := by
  cases r with
  | wire hi lo => exact (sequent_iff _ _ _).mpr (.wire hi lo)
  | on_atom t f n s =>
    refine (proof_iff _).mpr (fun v => compare v (Formula.eval_sequent v (n::t) f s)
      (Formula.eval_sequent v t f (.on (.atom n)::s)) ?_)
    exact ⟨fun deny m g => deny ⟨push_wire g.1 m.1,m.2⟩ g.2,
      fun deny m g => deny ⟨fun _ h => m.1 _ (.tail _ h),m.2⟩ ⟨m.1 _ (.head _),g⟩⟩
  | off_atom t f n s =>
    refine (proof_iff _).mpr (fun v => compare v (Formula.eval_sequent v t (n::f) s)
      (Formula.eval_sequent v t f (.off (.atom n)::s)) ?_)
    exact ⟨fun deny m g => deny ⟨m.1,push_wire g.1 m.2⟩ g.2,
      fun deny m g => deny ⟨m.1,fun _ h => m.2 _ (.tail _ h)⟩ ⟨m.2 _ (.head _),g⟩⟩
  | on_nand t f p q s =>
    apply (proof_iff _).mpr
    intro v
    have kids := (Formula.eval_both v _ _).trans
      (and_congr (Formula.eval_sequent v t f (.off p::s)) (Formula.eval_sequent v t f (.off q::s)))
    refine compare v kids (Formula.eval_sequent v t f (.on (.nand p q)::s)) ?_
    constructor
    · rintro ⟨l,r⟩ m g
      have yes : (!(p.eval v && q.eval v))=true := g.1
      cases hp : p.eval v with
      | false => exact l m ⟨hp,g.2⟩
      | true =>
        cases hq : q.eval v with
        | false => exact r m ⟨hq,g.2⟩
        | true => rw [hp,hq] at yes; exact Bool.noConfusion yes
    · intro deny
      constructor
      · intro m g
        apply deny m
        refine ⟨?_,g.2⟩
        change (!(p.eval v && q.eval v))=true
        rw [g.1]
        rfl
      · intro m g
        apply deny m
        refine ⟨?_,g.2⟩
        change (!(p.eval v && q.eval v))=true
        rw [g.1]
        cases p.eval v <;> rfl
  | off_nand t f p q s =>
    refine (proof_iff _).mpr (fun v => compare v (Formula.eval_sequent v t f (.on p::.on q::s))
      (Formula.eval_sequent v t f (.off (.nand p q)::s)) ?_)
    constructor
    · intro deny m g
      have no : (!(p.eval v && q.eval v))=false := g.1
      cases hp : p.eval v with
      | false => rw [hp] at no; exact Bool.noConfusion no
      | true =>
        cases hq : q.eval v with
        | false => rw [hp,hq] at no; exact Bool.noConfusion no
        | true => exact deny m ⟨hp,hq,g.2⟩
    · intro deny m g
      apply deny m
      refine ⟨?_,g.2.2⟩
      change (!(p.eval v && q.eval v))=false
      rw [g.1,g.2.1]
      rfl

def RuleLaws (P : Formula → Prop) :=
  (∀ a, SequentRule a → P a) ∧
    ∀ t f s, P (sequent t f s) ↔ Conflict t f s

theorem rule_laws : RuleLaws Provable :=
  ⟨fun _ => rule_provable,sequent_iff⟩

theorem Three.forced_rules {X : Type} {Q : X → X → Prop} {e f i : X}
    (h : Three Q e f i) : RuleLaws (Forced Q e f) :=
  ⟨fun a r => (h.forced_iff a).mpr (rule_provable r),
    fun t f s => (h.forced_iff _).trans (sequent_iff t f s)⟩

#print axioms Formula.eval_sequent
#print axioms Formula.eval_exchange
#print axioms SequentRule
#print axioms sequent_iff
#print axioms rule_provable
#print axioms RuleLaws
#print axioms rule_laws
#print axioms Three.forced_rules
end Concise.NativeIncidenceDiagram.LocalBook
