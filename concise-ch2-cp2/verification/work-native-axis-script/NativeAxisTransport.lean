import NativeAxisRules

/-! Transfer the support equation in both directions. Any supported
point belongs to the marked axis, since it must be the output of an
instruction. This makes the reverse comparison available even for
point predicates supplied without a numbering. -/
set_option genInjectivity false
set_option maxHeartbeats 2800000
namespace Concise.NativeIncidenceDiagram.LocalBook.Axis
open NativeIncidencePlane (Numeral)
open NativeClosureProof (Interpretation)
variable {X : Type} {Q : X → X → Prop} {e f i t x : X}
variable {V : Interpretation} {W U : X → Prop} {n : Nat} {xs : List Nat}

def Lift (Q : X → X → Prop) (e f : X) (V : Interpretation) (x : X) :=
  ∃ n, Numeral Q e f n x ∧ V n

theorem support_congr {V W : X → Prop} (g : ∀ x, V x ↔ W x) :
    Support Q e f t V ↔ Support Q e f t W := by
  have change_inputs (b : X) :
      (∃ a, RuleAt Q e f t a b ∧ Holds Q e f V a) ↔
      (∃ a, RuleAt Q e f t a b ∧ Holds Q e f W a) :=
    ⟨fun ⟨a,r,p⟩ => ⟨a,r,fun y m => (g y).mp (p y m)⟩,
      fun ⟨a,r,p⟩ => ⟨a,r,fun y m => (g y).mpr (p y m)⟩⟩
  exact ⟨fun s b => (g b).symm.trans ((s b).trans (change_inputs b)),
    fun s b => (g b).trans ((s b).trans (change_inputs b).symm)⟩

variable (h : Frame Q e f i)
include h

theorem lift_iff (key : Numeral Q e f n x) : Lift Q e f V x ↔ V n := by
  refine ⟨?_,fun g => ⟨n,key,g⟩⟩
  rintro ⟨m,k,g⟩
  exact (numeral_iff h k key).mp rfl ▸ g

theorem holds_iff (a : Pack Q e f xs x) :
    Holds Q e f (Lift Q e f V) x ↔ NativeClosureProof.Holds V xs := by
  constructor
  · intro p j hj
    obtain ⟨u,key⟩ := number h j
    exact (lift_iff h key).mp (p u ((hit_iff h a key).mpr hj))
  · intro p u hit
    obtain ⟨j,hj,key⟩ := (a.member h (num_single h)).mp hit
    exact ⟨j,key,p j hj⟩

variable (base : Book Q e f extended t)
include base

private theorem lifted_step :
    (∃ a, RuleAt Q e f t a x ∧ Holds Q e f (Lift Q e f V) a) ↔
    ∃ r, Listed r ∧ Numeral Q e f r.2 x ∧ NativeClosureProof.Holds V r.1 := by
  constructor
  · rintro ⟨a,row,ins⟩
    obtain ⟨r,hr,p,key⟩ := (rule_at_iff h base).mp row
    exact ⟨r,hr,key,(holds_iff h p).mp ins⟩
  · rintro ⟨r,hr,key,ins⟩
    obtain ⟨a,p⟩ := pack h r.1
    exact ⟨a,(rule_at_iff h base).mpr ⟨r,hr,p,key⟩,(holds_iff h p).mpr ins⟩

theorem support_iff :
    Support Q e f t (Lift Q e f V) ↔ InfiniteEquation V := by
  constructor
  · intro s n
    obtain ⟨x,key⟩ := number h n
    apply (lift_iff h key).symm.trans
    apply (s x).trans
    apply (lifted_step h base).trans
    exact ⟨fun ⟨r,hr,k,ins⟩ => ⟨r,hr,(numeral_iff h k key).mp rfl,ins⟩,
      fun ⟨r,hr,eq,ins⟩ => ⟨r,hr,eq.symm ▸ key,ins⟩⟩
  · intro s x
    apply Iff.trans _ (lifted_step h base).symm
    constructor
    · rintro ⟨j,key,g⟩
      obtain ⟨r,hr,rfl,ins⟩ := (s j).mp g
      exact ⟨r,hr,key,ins⟩
    · rintro ⟨r,hr,key,ins⟩
      exact ⟨r.2,key,(s _).mpr ⟨r,hr,rfl,ins⟩⟩

theorem support_mark (s : Support Q e f t W) (g : W x) : Mark Q e f x := by
  obtain ⟨_,row,_⟩ := (s x).mp g
  obtain ⟨_,_,_,key⟩ := (rule_at_iff h base).mp row
  exact Mark.of_numeral key

theorem support_values (s : Support Q e f t W) (g : ∃ x, W x) :
    ∀ x, W x ↔ Mark Q e f x := by
  let V : Interpretation := fun n => ∃ x, Numeral Q e f n x ∧ W x
  have eq (x) : W x ↔ Lift Q e f V x := by
    constructor
    · intro w
      obtain ⟨j,key⟩ := (support_mark h base s w).numeral
      exact ⟨j,key,x,key,w⟩
    · rintro ⟨j,key,y,other,w⟩
      exact num_single h j y x other key ▸ w
  have numbered := (support_iff h base).mp ((support_congr eq).mp s)
  obtain ⟨y,hy⟩ := g
  obtain ⟨n,_,seed⟩ := (eq y).mp hy
  have all := infinite_nonempty_iff.mp ⟨numbered,n,seed⟩
  refine fun x => ⟨support_mark h base s,fun m => ?_⟩
  obtain ⟨j,key⟩ := m.numeral
  exact (eq x).mpr ⟨j,key,all j⟩

theorem support_nonempty_iff :
    Support Q e f t W ∧ (∃ x, W x) ↔ ∀ x, W x ↔ Mark Q e f x := by
  refine ⟨fun ⟨s,g⟩ => support_values h base s g,fun eq => ?_⟩
  have all : InfiniteEquation (fun _ => True) := infinite_iff.mpr (fun _ => Iff.rfl)
  have names (x) : Lift Q e f (fun _ => True) x ↔ Mark Q e f x := by
    refine ⟨fun ⟨_,key,_⟩ => Mark.of_numeral key,fun m => ?_⟩
    obtain ⟨j,key⟩ := m.numeral
    exact ⟨j,key,True.intro⟩
  exact ⟨(support_congr (fun x => (eq x).trans (names x).symm)).mpr
    ((support_iff h base).mpr all),e,(eq e).mpr (Mark.unit h)⟩

theorem support_unique (s : Support Q e f t W) (g : ∃ x, W x)
    (u : Support Q e f t U) (k : ∃ x, U x) : ∀ x, W x ↔ U x :=
  fun x => (support_values h base s g x).trans (support_values h base u k x).symm

#print axioms Lift
#print axioms support_congr
#print axioms lift_iff
#print axioms holds_iff
#print axioms lifted_step
#print axioms support_iff
#print axioms support_mark
#print axioms support_values
#print axioms support_nonempty_iff
#print axioms support_unique
end Concise.NativeIncidenceDiagram.LocalBook.Axis
