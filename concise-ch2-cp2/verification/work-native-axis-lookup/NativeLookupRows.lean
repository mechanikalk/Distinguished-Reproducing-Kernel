import NativeLookupPosition

/-! Use the position of a rule, not an equality signal, to read its inputs.
Every interpretation of a located input must hold. This is meaningful before
we know whether the address of a proposition is unique. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Axis
open NativeIncidencePlane (Numeral Origin)
variable {X : Type} {Q : X → X → Prop} {e f i a b x y k t : X} {n j : Nat}

def SymbolAt {A : Type} (xs : List A) (n : Nat) (w : A) :=
  List.rec (motive := fun _ => Nat → Prop) (fun _ => False)
    (fun a _ more j => Nat.casesOn (motive := fun _ => Prop) j (a=w) more) xs n

/-- Purely positional access to any stored symbol, using any drawing of its index. -/
theorem Serial.at_position {A : Type} {R : A → X → Prop} {xs : List A} {w : A}
    (p : Serial Q e f R xs a) (key : SymbolAt xs n w) :
    ∃ x, R w x ∧ ∀ k, Numeral Q e f n k → Locate Q e f a k x := by
  induction p generalizing n with
  | empty =>
    exact False.elim key
  | @push symbol _ _ _ _ head tail c ih =>
    cases n with
    | zero =>
      cases (show symbol=w from key)
      exact ⟨_,head,fun _ ho _ first _ => first _ _ _ c ho⟩
    | succ m =>
      obtain ⟨x,g,loc⟩ := ih (n:=m) key
      refine ⟨x,g,?_⟩
      rintro _ ⟨u,hu,step⟩ P first next
      exact next _ _ _ _ _ c step (loc u hu P first next)

/-- Checking every reading prevents picking a favorable alias. -/
def PriorTruth (Q : X → X → Prop) (e f i x : X) :=
  ∀ j, Numeral Q e f j x → readings Q e f i j

def Back (Q : X → X → Prop) (e f i t : X) (n : Nat) :=
  ∀ k r a b, Locate Q e f t k r → Cell Q e f a b r → Numeral Q e f n b →
    readings Q e f i n → ByLocation Q e f (PriorTruth Q e f i) a

def ThreeBack (Q : X → X → Prop) (e f i t : X) :=
  Back Q e f i t 15 ∧ Back Q e f i t 1 ∧ Back Q e f i t 14

def RowEquation (Q : X → X → Prop) (e f i t : X) :=
  ∀ k r a b, Locate Q e f t k r → Cell Q e f a b r → ∀ n, Numeral Q e f n b →
    (readings Q e f i n ↔ ByLocation Q e f (PriorTruth Q e f i) a)

/-- The output address itself selects its instruction in the initial book.
Shorter paths select inputs inside it. No premise about totality, separation,
termination, soundness or the existence of a true entry is used. -/
theorem Back.input (g : Back Q e f i t n) (table : Initial Q e f t)
    {xs : List Nat} (atRow : SymbolAt extended n (xs,n)) (hn : n < 17)
    (out : meaning Q e f i n) {d : Nat} (atInput : SymbolAt xs d j)
    (bound : d ≤ n) (hj : j < 17) : meaning Q e f i j := by
  obtain ⟨r,⟨a,b,ins,key,c⟩,row⟩ := (initial_iff.mp table).at_position atRow
  have prior := g b r a b (row b key) c key ((old_reading hn).mpr out)
  obtain ⟨x,num,loc⟩ := ins.at_position atInput
  obtain ⟨k,hk⟩ := earlier_key key bound
  exact (old_reading hj).mp (prior k x (loc k hk) j num)

theorem ThreeBack.pressure (g : ThreeBack Q e f i t) (table : Initial Q e f t) :
    Pressure Q e f i := by
  have fork (w : Fork Q) : LeanPencils Q e f :=
    g.1.input table (xs:=[1,2,3,4,5]) rfl (by decide) w
      (d:=0) (j:=1) rfl (by decide) (by decide)
  have point (w : LeanPencils Q e f) : PointGround Q e f i :=
    g.2.1.input table (xs:=[16]) rfl (by decide) w
      (d:=0) (j:=16) rfl (by decide) (by decide)
  refine ⟨fork,fun w => ⟨(point w).noBox,(point w).limits⟩,?_⟩
  intro absent
  have get {j d : Nat} (index : SymbolAt [0,1,2,3,4,5,6,7] d j)
      (le : d ≤ 14) (lt : j < 17) : meaning Q e f i j :=
    g.2.2.input table (xs:=[0,1,2,3,4,5,6,7]) rfl (by decide) absent index le lt
  exact ⟨⟨get (d:=1) (j:=1) rfl (by decide) (by decide),
    get (d:=2) (j:=2) rfl (by decide) (by decide),
    get (d:=3) (j:=3) rfl (by decide) (by decide),
    get (d:=4) (j:=4) rfl (by decide) (by decide)⟩,
    get (d:=5) (j:=5) rfl (by decide) (by decide),
    get (d:=6) (j:=6) rfl (by decide) (by decide)⟩

theorem RowEquation.back (g : RowEquation Q e f i t) : ThreeBack Q e f i t :=
  let all : ∀ n, Back Q e f i t n := fun n k r a b loc c key => (g k r a b loc c n key).mp
  ⟨all 15,all 1,all 14⟩

theorem pressure_rows (g : Pressure Q e f i) (table : Initial Q e f t) :
    RowEquation Q e f i t := by
  have h := from_pressure g
  intro k r a b loc c n key
  have entry : Entry Q e f t a b := ⟨r,locate_hit h loc,c⟩
  have book := initial_iff.mp table
  have lt := (entry_output h book key).mp ⟨a,entry⟩
  obtain ⟨rule,member,pack,_⟩ := (entry_iff h book).mp entry
  constructor
  · intro _ u x found j num
    exact g.twenty j (extended_indexed.inputs rule member j
      ((hit_iff h pack num).mp (locate_hit h found)))
  · exact fun _ => g.twenty n lt

theorem threeBack_iff (table : Initial Q e f t) :
    ThreeBack Q e f i t ↔ Pressure Q e f i :=
  ⟨fun s => s.pressure table,fun g => (pressure_rows g table).back⟩

theorem rowEquation_iff (table : Initial Q e f t) :
    RowEquation Q e f i t ↔ Pressure Q e f i :=
  ⟨fun s => s.back.pressure table,fun g => pressure_rows g table⟩

#print axioms Serial.at_position
#print axioms Back.input
#print axioms ThreeBack.pressure
#print axioms RowEquation.back
#print axioms pressure_rows
#print axioms threeBack_iff
#print axioms rowEquation_iff
end Concise.NativeIncidenceDiagram.LocalBook.Axis
