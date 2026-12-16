import Comparison
import Fold

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
open Direction

variable {X : Type} {Q : X → X → Prop} {e : X}
variable {K L U V : X → X → X → Prop} {Z T : Prop}

/-- Finite histories, allowing the three operations in any order.
    A full trial recomputes the other table by duality. Observation
    reads both the relation and the unit from either current table.
    None of the steps tests agreement with the initial tables. -/
def hs_course (K L : X → X → X → Prop) (Z : Prop)
    (U V : X → X → X → Prop) (T : Prop) : Prop :=
  ∀ C : (X → X → X → Prop) → (X → X → X → Prop) → Prop → Prop,
    C K L Z →
    (∀ A B P J, C A B P → pure_chain A B P J → C A B J) →
    (∀ A B P D, C A B P → FullReply A D → C D (hs_dual D) P) →
    (∀ A B P R i D E, C A B P →
      ((Equivalent R (Links A) ∧ ∃ a, ConstantRow A a i) ∨
       (Equivalent R (Links B) ∧ ∃ a, ConstantRow B a i)) →
      Concise.ContactInput.observe R i D E → C D E P) →
    C U V T

theorem hs_course_start : hs_course K L Z K L Z :=
  fun _ start _ _ _ => start

/-- Reading back a later proposition needs no input validity, no
    comparison theorem, and no assumption about the starting pair. -/
theorem hs_course_read (h : hs_course K L Z U V T) : T → Z :=
  h (fun _ _ P => P → Z) (fun z => z)
    (fun _ _ _ _ prev chain t => prev (pure_chain_read chain t))
    (fun _ _ _ _ prev _ => prev) (fun _ _ _ _ _ _ _ prev _ _ => prev)

/-- Entry agreement is preserved at every step. This safety result
    does not assume that any productive trial exists. -/
theorem hs_course_exact (s : rax_solution Q e K L) (pin : DistinctAxis Q e)
    (path : hs_course K L Z U V T) : Agree U K ∧ Agree V L ∧ (T ↔ Z) := by
  let C (A B : X → X → X → Prop) (P : Prop) := Agree A K ∧ Agree B L ∧ (P ↔ Z)
  refine path C ⟨fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl,Iff.rfl⟩ ?_ ?_ ?_
  · rintro A B P J ⟨a,b,p⟩ chain
    exact ⟨a,b,(au_chain_iff (rax_solution_iff.mp (hs_replace_tables s a b)) chain).trans p⟩
  · rintro A B P D ⟨a,b,p⟩ run
    have t := hs_replace_tables s a b
    have thin : Thin (Links A) := fun {_ _} row => (hs_productive_iff t pin).mp ⟨D,run⟩ row
    obtain ⟨same,next,_⟩ := (hs_compact_replies t pin thin).2.2 D run
    exact ⟨fun x y z => (same x y z).symm.trans (a x y z),
      fun x y z => ((hs_group_duality next).1 x y z).trans (b x y z),p⟩
  rintro A B P R i D E ⟨a,b,p⟩ read obs
  have t := hs_replace_tables s a b
  have unit := hs_exact_units t pin
  have cite : i=e ∧ (Equivalent R (Links A) ∨ Equivalent R (Links B)) :=
    read.elim (fun h => ⟨(unit.1 i).mp h.2,.inl h.1⟩) (fun h => ⟨(unit.2 i).mp h.2,.inr h.1⟩)
  obtain ⟨rfl,face⟩ := cite
  obtain ⟨d,f⟩ := (hs_exact_repeat t R face D E).mp obs
  exact ⟨fun x y z => (d x y z).trans (a x y z),fun x y z => (f x y z).trans (b x y z),p⟩

/-- Every finite endpoint admits a further full comparison. Both
    tables still carry the common results and verify the initial
    proposition exactly when that proposition holds. -/
def hs_ongoing (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop) : Prop :=
  ∀ Z U V T, hs_course K L Z U V T →
    Agree U K ∧ Agree V L ∧ hs_shared Q e U V ∧
    WholeComparison U ∧ (∃ A, FullReply U A) ∧ (∀ a b c, Trial U a b c → a=e) ∧
    (∀ P, P ↔ hs_member U V P) ∧ (VerifiedBit U T ↔ Z) ∧ (VerifiedBit V T ↔ Z)

theorem hs_course_continue (s : rax_solution Q e K L) (pin : DistinctAxis Q e)
    (thin : Thin (Links K)) : hs_ongoing Q e K L := by
  intro Z U V T path
  obtain ⟨a,b,p⟩ := hs_course_exact s pin path
  have t := hs_replace_tables s a b
  have link := au_links a
  have same : Thin (Links U) := fun {_ _} row =>
    thin (fun z => (link _ z).symm.trans ((row z).trans (link _ z)))
  obtain ⟨whole,next,_⟩ := hs_compact_replies t pin same
  have read := hs_exact_verified t T
  exact ⟨a,b,hs_at_pair t pin,whole,next,fun _ _ _ => hs_trial_unit t pin,
    hs_member_rule t,read.1.trans p,read.2.trans p⟩

/-- For the original names, the exact condition for continual
    comparison is the shared structure and thinness on the compact side. -/
theorem hs_ongoing_iff :
    hs_ongoing Q e K L ↔ hs_shared Q e K L ∧ Thin (Links K) := by
  constructor
  · intro h
    obtain ⟨_,_,shared,_,next,_⟩ := h True K L True hs_course_start
    obtain ⟨s,pin⟩ := hs_shared_recover shared
    exact ⟨shared,(hs_productive_iff s pin).mp next⟩
  rintro ⟨shared,thin⟩
  obtain ⟨s,pin⟩ := hs_shared_recover shared
  exact hs_course_continue s pin thin

/-- One may restart at any endpoint, on its own pair. The endpoint
    also records the original rule for continued comparison. -/
theorem hs_later (h : hs_ongoing Q e K L) (path : hs_course K L Z U V T) :
    hs_ongoing Q e U V ∧ hs_member U V (hs_ongoing Q e K L) ∧ (hs_member U V T ↔ Z) := by
  obtain ⟨_,_,shared,_,next,_,rule,_,_⟩ := h Z U V T path
  obtain ⟨s,pin⟩ := hs_shared_recover shared
  obtain ⟨init,axis⟩ := hs_shared_recover (hs_ongoing_iff.mp h).1
  exact ⟨hs_ongoing_iff.mpr ⟨shared,(hs_productive_iff s pin).mp next⟩,
    (rule _).mp h,(rule T).symm.trans (hs_course_exact init axis path).2.2⟩

/-- A full reply is a genuine first step of the mixed history. -/
theorem hs_after_reply {A : X → X → X → Prop} (run : FullReply K A)
    (path : hs_course A (hs_dual A) Z U V T) : hs_course K L Z U V T :=
  fun C start write reply read =>
    path C (reply K L Z A start run) write reply read

/-- Read a single later record. Neither a valid first trial nor any
    prior continuation property is needed for this direction. -/
theorem hs_endpoint_recover {Y : Type} {W : Y → Y → Prop} {F : X → Y → Prop}
    {i : Y} {A B C D E G : Y → Y → Y → Prop} {P : Prop}
    (d : Bridge Q W F) (di : F e i) (sep : ∀ a b, SameRow W a b → a=b)
    (ax : ∀ x y a, Radial Q e x → F x a → F y a → y=x)
    (k : ir_carry F K A) (l : ir_carry F L B)
    (path : hs_course C D (hs_ongoing W i A B) E G P) (saved : hs_member E G P) :
    rax_solution Q e K L ∧ DistinctAxis Q e := by
  have ongoing := hs_course_read path (hs_member_read saved)
  have shared := (ongoing True A B True hs_course_start).2.2.1
  have sol := (hs_shared_recover shared).1
  refine ⟨hs_row_pull d di k l sol,?_⟩
  intro x y rx row
  obtain ⟨a,xa⟩ := d.left x
  obtain ⟨b,yb⟩ := d.left y
  have eq := (hs_row_names d sep yb xa).mp row
  exact ax x y a rx xa (eq ▸ yb)

/-- A full reply on occupied rows records the rule for continued
    comparison. Every subsequent finite endpoint can read that rule. -/
def hs_response (Q : X → X → Prop) : Prop :=
  ∃ (e : X) (K L : X → X → X → Prop)
    (Y : Type) (W : Y → Y → Prop) (F : X → Y → Prop) (i : Y) (U V : Y → Y → Y → Prop),
    Bridge Q W F ∧ F e i ∧ (∀ a b, SameRow W a b → a=b) ∧
    (∀ x y a, Radial Q e x → F x a → F y a → y=x) ∧
    ir_carry F K U ∧ ir_carry F L V ∧
    ∃ A, FullReply U A ∧
      ∀ D E P, hs_course A (hs_dual A) (hs_ongoing W i U V) D E P → hs_member D E P

theorem hs_response_iff : Concise.ContactInput.datum Q ↔ hs_response Q := by
  constructor
  · intro h
    obtain ⟨e,K,L,s,pin⟩ := hs_exact_criterion.mp h
    obtain ⟨Y,W,F,i,U,V,d,di,sep,k,l,t,_,⟨A,run⟩,_⟩ := hs_occupied_comparison s pin
    have cont := hs_course_continue t (fun {_ _} _ row => sep _ _ row) (hs_compact_thin t sep)
    refine ⟨e,K,L,Y,W,F,i,U,V,d,di,sep,?_,k,l,A,run,?_⟩
    · exact fun _ _ _ rx xa ya => pin rx ((hs_row_names d sep ya xa).mpr rfl)
    intro D E P path
    exact (hs_later cont (hs_after_reply run path)).2.2.mpr cont
  rintro ⟨e,K,L,Y,W,F,i,U,V,d,di,sep,ax,k,l,A,_,read⟩
  have stored := read A (hs_dual A) _ hs_course_start
  exact hs_exact_criterion.mpr ⟨e,K,L,hs_endpoint_recover d di sep ax k l
    (hs_course_start (Z := hs_ongoing W i U V)) stored⟩

#print axioms hs_response_iff
#print axioms hs_endpoint_recover
#print axioms hs_later
#print axioms hs_course_read
#print axioms hs_course_exact
#print axioms hs_ongoing_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
