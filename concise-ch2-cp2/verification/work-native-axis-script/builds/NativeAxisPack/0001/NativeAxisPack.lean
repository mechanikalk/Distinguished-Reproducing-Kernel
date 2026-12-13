import NativeAxisTests

/-! External comparison only. Each finite script or table corresponds
to exactly one point. All words over marked addresses and all well
formed programs are obtained, not just a family of examples. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Axis
open NativeIncidencePlane (Origin Radial Plus Times)
variable {X : Type} {Q : X → X → Prop} {e f i o x y z a b c d u v w t k l : X}
open NativeIncidencePlane (Numeral)
open NativeClosureProof (Table Rule)
variable {xs ys p : List Nat} {n m : Nat} {T : Table} {r : Rule}

inductive Serial {A : Type} (Q : X → X → Prop) (e f : X) (R : A → X → Prop) :
    List A → X → Prop where
  | empty {o} : Origin Q o → Serial Q e f R [] o
  | push {a as u v w} : R a u → Serial Q e f R as v → Cell Q e f u v w →
      Serial Q e f R (a::as) w

namespace Serial
variable {A : Type} {R : A → X → Prop} {as bs : List A} {B : X → Prop}

theorem word (g : Serial Q e f R as x) (ok : ∀ a x, R a x → B x) : Word Q e f B x := by
  induction g with
  | empty ho => exact .empty ho
  | push u _ c ih => exact ih.push (ok _ _ u) c

theorem mark (g : Serial Q e f R as x) (h : Three Q e f i) : Mark Q e f x := by
  cases g with
  | empty ho => exact .zero ho
  | push _ _ c => exact c.mark h

theorem make (h : Three Q e f i) (total : ∀ a, ∃ x, R a x ∧ Mark Q e f x) (as : List A) :
    ∃ x, Serial Q e f R as x := by
  induction as with
  | nil =>
    obtain ⟨_,_,r,_,_⟩ := h.ground
    obtain ⟨_,ho⟩ := r.origin
    exact ⟨_,.empty ho⟩
  | cons a _ ih =>
    obtain ⟨_,u,m⟩ := total a
    obtain ⟨_,v⟩ := ih
    obtain ⟨_,c⟩ := cell_exists h m (v.mark h)
    exact ⟨_,.push u v c⟩

theorem read (w : Word Q e f B x) (ok : ∀ x, B x → ∃ a, R a x) :
    ∃ as, Serial Q e f R as x := by
  refine w (fun z => ∃ as, Serial Q e f R as z) (fun _ ho => ⟨[],.empty ho⟩) ?_
  intro a _ _ ba tail c
  obtain ⟨_,g⟩ := ok a ba
  obtain ⟨_,t⟩ := tail
  exact ⟨_,.push g t c⟩

theorem single (g : Serial Q e f R as x) (h : Three Q e f i)
    (one : ∀ a x y, R a x → R a y → x=y) (k : Serial Q e f R as y) : x=y := by
  induction g generalizing y with
  | empty ho =>
    cases k with
    | empty hz => exact h.ground.2.moves.zero_unique ho hz
  | push u _ c ih =>
    cases k with
    | push v t d =>
      obtain rfl := one _ _ _ u v
      obtain rfl := ih t
      exact c.single h d

theorem unique (g : Serial Q e f R as x) (h : Three Q e f i)
    (one : ∀ a b x, R a x → R b x → a=b) (k : Serial Q e f R bs x) : as=bs := by
  induction g generalizing bs with
  | empty ho =>
    cases k with
    | empty => rfl
    | push _ _ c => exact False.elim (c.fresh h ho)
  | push u _ c ih =>
    cases k with
    | empty ho => exact False.elim (c.fresh h ho)
    | push v t d =>
      obtain ⟨rfl,rfl⟩ := cell_injective h c d
      obtain rfl := one _ _ _ u v
      obtain rfl := ih t
      rfl

theorem member (g : Serial Q e f R as x) (h : Three Q e f i)
    (one : ∀ a x y, R a x → R a y → x=y) :
    Hit Q e f y x ↔ ∃ a, a ∈ as ∧ R a y := by
  induction g with
  | empty ho =>
    exact ⟨fun b => False.elim (hit_empty h ho b),fun ⟨_,m,_⟩ => nomatch m⟩
  | push u _ c ih =>
    apply (hit_cell h c).trans
    constructor
    · rintro (rfl|later)
      · exact ⟨_,.head _,u⟩
      · obtain ⟨_,m,w⟩ := ih.mp later
        exact ⟨_,.tail _ m,w⟩
    · rintro ⟨a,m,w⟩
      cases m with
      | head => exact .inl (one _ _ _ w u)
      | tail _ k => exact .inr (ih.mpr ⟨a,k,w⟩)
end Serial

abbrev Pack (Q : X → X → Prop) (e f : X) := Serial Q e f (Numeral Q e f)
def Row (Q : X → X → Prop) (e f : X) (r : Rule) (z : X) :=
  ∃ x y, Pack Q e f r.1 x ∧ Numeral Q e f r.2 y ∧ Cell Q e f x y z
abbrev Book (Q : X → X → Prop) (e f : X) := Serial Q e f (Row Q e f)

theorem pack_tape (g : Pack Q e f xs x) : Tape Q e f x :=
  g.word (fun _ _ t => Mark.of_numeral t)

theorem read_tape (g : Tape Q e f x) : ∃ xs, Pack Q e f xs x :=
  Serial.read g (fun _ m => m.numeral)

theorem book_manual (g : Book Q e f T t) : Manual Q e f t :=
  g.word (fun _ _ ⟨_,_,p,_,c⟩ => ⟨_,_,pack_tape p,c⟩)

theorem read_manual (g : Manual Q e f t) : ∃ T, Book Q e f T t := by
  refine Serial.read g ?_
  rintro _ ⟨_,_,a,c⟩
  obtain ⟨xs,p⟩ := read_tape a
  obtain ⟨n,g⟩ := c.2.1.numeral
  exact ⟨(xs,n),_,_,p,g,c⟩

variable (h : Three Q e f i)
include h

theorem pack (xs : List Nat) : ∃ x, Pack Q e f xs x := by
  refine Serial.make h ?_ xs
  intro n
  obtain ⟨_,g⟩ := PointCheck.number h n
  exact ⟨_,g,Mark.of_numeral g⟩

theorem row (r : Rule) : ∃ z, Row Q e f r z ∧ Mark Q e f z := by
  obtain ⟨_,p⟩ := pack h r.1
  obtain ⟨_,n⟩ := PointCheck.number h r.2
  obtain ⟨_,c⟩ := cell_exists h (p.mark h) (Mark.of_numeral n)
  exact ⟨_,⟨_,_,p,n,c⟩,c.mark h⟩

theorem book (T : Table) : ∃ t, Book Q e f T t := Serial.make h (row h) T

theorem num_single (n : Nat) (x y : X) (u : Numeral Q e f n x) (v : Numeral Q e f n y) :
    x=y := (PointCheck.numeral_iff h u v).mpr rfl

theorem pack_single (g : Pack Q e f xs x) (k : Pack Q e f xs y) : x=y :=
  g.single h (num_single h) k

theorem pack_unique (g : Pack Q e f xs x) (k : Pack Q e f ys x) : xs=ys :=
  g.unique h (fun _ _ _ a b => (PointCheck.numeral_iff h a b).mp rfl) k

theorem row_single (r : Rule) (x y : X) (a : Row Q e f r x) (b : Row Q e f r y) : x=y := by
  obtain ⟨_,_,p,n,c⟩ := a
  obtain ⟨_,_,q,m,d⟩ := b
  obtain rfl := pack_single h p q
  obtain rfl := (PointCheck.numeral_iff h n m).mpr rfl
  exact c.single h d

theorem row_unique (r s : Rule) (x : X) (a : Row Q e f r x) (b : Row Q e f s x) : r=s := by
  obtain ⟨_,_,p,n,c⟩ := a
  obtain ⟨_,_,q,m,d⟩ := b
  obtain ⟨rfl,rfl⟩ := cell_injective h c d
  exact Prod.ext (pack_unique h p q) ((PointCheck.numeral_iff h n m).mp rfl)

theorem book_single (g : Book Q e f T x) (k : Book Q e f T y) : x=y :=
  g.single h (row_single h) k

theorem book_unique {U : Table} (g : Book Q e f T x) (k : Book Q e f U x) : T=U :=
  g.unique h (row_unique h) k

#print axioms book_unique
#print axioms read_manual
end Concise.NativeIncidenceDiagram.LocalBook.Axis
