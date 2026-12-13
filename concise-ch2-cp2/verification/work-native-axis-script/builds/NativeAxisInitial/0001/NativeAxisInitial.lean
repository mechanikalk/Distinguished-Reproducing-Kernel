import NativeAxisRules

/-! The starting diagram is a finite expression of the origin, successor,
and pairing alone. It does not quantify over counts or over lists.
The comparison below checks the order and contents of every row. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Axis
open NativeIncidencePlane (Origin Radial Plus Times)
variable {X : Type} {Q : X → X → Prop} {e f i o x y z a b c d u v w t k l : X}

def Next (Q : X → X → Prop) (e f : X) (A : X → Prop) (x : X) :=
  ∃ y, A y ∧ Plus Q e f y e x

def Join (Q : X → X → Prop) (e f : X) (A B : X → Prop) (z : X) :=
  ∃ a b, A a ∧ B b ∧ Cell Q e f a b z

def Initial (Q : X → X → Prop) (e f : X) : X → Prop :=
  let up := Next Q e f
  let pair := Join Q e f
  let z := Origin Q
  let m1 := up z
  let m2 := up m1
  let m3 := up m2
  let m4 := up m3
  let m5 := up m4
  let m6 := up m5
  let m7 := up m6
  let m8 := up m7
  let m9 := up m8
  let m10 := up m9
  let m11 := up m10
  let m12 := up m11
  let m13 := up m12
  let m14 := up m13
  let m15 := up m14
  let m16 := up m15
  let m17 := up m16
  let m18 := up m17
  let m19 := up m18
  let core := fun tail => pair m1 (pair m2 (pair m3 (pair m4 (pair m5 tail))))
  let root := pair m16 z
  let six := core (pair m6 z)
  let eight := core (pair m8 z)
  let witness := core (pair m6 (pair m14 z))
  let add := fun ins out => pair (pair ins out)
  add root z <| add root m1 <| add root m2 <| add root m3 <|
  add root m4 <| add root m5 <| add root m6 <| add root m7 <|
  add six m8 <| add eight m9 <| add eight m10 <|
  add (core (pair m7 (pair m9 (pair m10 z)))) m11 <|
  add (pair m1 (pair m9 (pair m10 (pair m11 z)))) m12 <|
  add (pair m1 (pair m9 (pair m11 (pair m12 z)))) m13 <|
  add (pair z (core (pair m6 (pair m7 z)))) m14 <|
  add (core z) m15 <|
  add (pair m1 (pair m9 (pair m10 (pair m13 (pair m14 z))))) m16 <|
  add witness m17 <| add (core z) m18 <| add witness m19 z

open NativeClosureProof (Rule)
open NativeIncidencePlane (Numeral)
variable {A : Type} {R : A → X → Prop}

def layout (Q : X → X → Prop) (e f : X) (R : A → X → Prop) : List A → X → Prop
  | [] => Origin Q
  | a::as => Join Q e f (R a) (layout Q e f R as)

theorem layout_iff {S : A → X → Prop} (g : ∀ a x, R a x ↔ S a x) (as : List A) (z : X) :
    layout Q e f R as z ↔ Serial Q e f S as z := by
  induction as generalizing z with
  | nil =>
    constructor
    · exact fun ho => .empty ho
    · intro k; cases k with | empty ho => exact ho
  | cons a as ih =>
    constructor
    · rintro ⟨_,_,ha,b,c⟩
      exact .push ((g _ _).mp ha) ((ih _).mp b) c
    · intro k
      cases k with
      | push u t c => exact ⟨_,_,(g _ _).mpr u,(ih _).mpr t,c⟩

def lineLayout (Q : X → X → Prop) (e f : X) (r : Rule) :=
  Join Q e f (layout Q e f (Numeral Q e f) r.1) (Numeral Q e f r.2)

theorem initial_iff : Initial Q e f t ↔ Book Q e f extended t := by
  change layout Q e f (lineLayout Q e f) extended t ↔ _
  apply layout_iff
  intro r z
  have a : ∀ x, layout Q e f (Numeral Q e f) r.1 x ↔ Pack Q e f r.1 x :=
    layout_iff (fun _ _ => Iff.rfl) _
  exact ⟨fun ⟨_,_,g,n,c⟩ => ⟨_,_,(a _).mp g,n,c⟩,
    fun ⟨_,_,g,n,c⟩ => ⟨_,_,(a _).mpr g,n,c⟩⟩

theorem initial_unique (h : Frame Q e f i) :
    ∃ t, Initial Q e f t ∧ ∀ s, Initial Q e f s → s=t := by
  obtain ⟨t,g⟩ := book h extended
  exact ⟨t,initial_iff.mpr g,fun _ w => book_single h (initial_iff.mp w) g⟩

theorem initial_proper (h : Frame Q e f i) (base : Initial Q e f t) :
    ∀ a b, Entry Q e f t a b → ¬ Hit Q e f b a := by
  intro a b g
  obtain ⟨r,hr,w,k⟩ := (entry_iff h (initial_iff.mp base)).mp g
  exact fun hit => extended_proper r hr ((hit_iff h w k).mp hit)

#print axioms Initial
#print axioms initial_iff
#print axioms initial_unique
#print axioms initial_proper
end Concise.NativeIncidenceDiagram.LocalBook.Axis
