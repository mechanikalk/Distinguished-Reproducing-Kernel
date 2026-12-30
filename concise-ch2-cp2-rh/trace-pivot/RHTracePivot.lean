import RHOpposed

/- Finite matrices over the recovered scalar axis. All equalities
   between entries compare their rows, including at the empty sum. -/
set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.TracePivot
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q M D P : X → X → Prop} {e o f x y z : X}

/-- An entry may have several names. Its row is uniquely determined. -/
structure Scalar (w : rw_marked Q e o f M D P) where
  name : X → Prop
  total : ∃ x, name x
  axis : ∀ {x}, name x → Aligned Q e x
  single : ∀ {x y}, name x → name y → SameRow Q x y

variable {w : rw_marked Q e o f M D P} {a b c d : Scalar w}

def eqv (a b : Scalar w) := ∀ x y, a.name x → b.name y → SameRow Q x y
local infix:50 " ≐ " => eqv

theorem witness (ax : a.name x) (by' : b.name y) (r : SameRow Q x y) : a ≐ b :=
  fun _ _ i j => am_trans (a.single i ax) (am_trans r (b.single by' j))

theorem refl (a : Scalar w) : a ≐ a := fun _ _ => a.single
theorem rev (h : a ≐ b) : b ≐ a := fun x y i j => am_rev (h y x j i)
theorem chain (h : a ≐ b) (k : b ≐ c) : a ≐ c := by
  obtain ⟨y,r⟩ := b.total
  exact fun x z i j => am_trans (h x y i r) (k y z r j)

def lit (w : rw_marked Q e o f M D P) (x : X) (ax : Aligned Q e x) : Scalar w :=
  ⟨fun y => y = x,⟨x,rfl⟩,fun r => r.symm ▸ ax,by
    intro i j p q
    cases p
    cases q
    exact am_refl⟩

def zero (w : rw_marked Q e o f M D P) : Scalar w := lit w o (am_null w)
def unit (w : rw_marked Q e o f M D P) : Scalar w := lit w e am_unit

theorem zero_rep (w : rw_marked Q e o f M D P) : (zero w).name o := rfl
theorem unit_rep (w : rw_marked Q e o f M D P) : (unit w).name e := rfl

def add (a b : Scalar w) : Scalar w where
  name z := ∃ x y, a.name x ∧ b.name y ∧ IntrinsicSum Q x y z
  total := by
    obtain ⟨x,i⟩ := a.total
    obtain ⟨y,j⟩ := b.total
    obtain ⟨z,p⟩ := (an_group w).reversible.toProbeSum.total x y
    exact ⟨z,x,y,i,j,p⟩
  axis := by
    rintro _ ⟨_,_,i,j,p⟩
    exact an_sum_axis w (a.axis i) (b.axis j) p
  single := by
    rintro _ _ ⟨_,_,i,j,p⟩ ⟨_,_,k,l,q⟩
    exact (an_group w).single ((ag_rows w (a.single i k) (b.single j l) am_refl).mp p) q

def mul (a b : Scalar w) : Scalar w where
  name z := ∃ x y, a.name x ∧ b.name y ∧ am_mul Q e o x y z
  total := by
    obtain ⟨x,i⟩ := a.total
    obtain ⟨y,j⟩ := b.total
    obtain ⟨z,p,_⟩ := am_total w (a.axis i) y
    exact ⟨z,x,y,i,j,p⟩
  axis := by
    rintro _ ⟨_,_,_,j,p⟩
    exact am_closed w p (b.axis j)
  single := by
    rintro _ _ ⟨_,_,i,j,p⟩ ⟨_,_,k,l,q⟩
    exact am_congr w p q (a.single i k) (b.single j l)

def sub (a b : Scalar w) : Scalar w where
  name z := ∃ x y, a.name x ∧ b.name y ∧ IntrinsicSum Q y z x
  total := by
    obtain ⟨x,i⟩ := a.total
    obtain ⟨y,j⟩ := b.total
    obtain ⟨z,p⟩ := (an_group w).reversible.onto y x
    exact ⟨z,x,y,i,j,p⟩
  axis := by
    rintro _ ⟨_,_,i,j,p⟩
    exact az_diff_axis w (b.axis j) (a.axis i) p
  single := by
    rintro _ _ ⟨_,_,i,j,p⟩ ⟨_,_,k,l,q⟩
    exact (an_group w).cancel ((ag_rows w (b.single j l) am_refl am_refl).mp p) q (a.single i k)

local infixl:65 " +ᵣ " => add
local infixl:65 " -ᵣ " => sub
local infixl:70 " *ᵣ " => mul

theorem plus (i : a.name x) (j : b.name y) (s : IntrinsicSum Q x y z) :
    (a +ᵣ b).name z := ⟨x,y,i,j,s⟩

theorem times (i : a.name x) (j : b.name y) (p : am_mul Q e o x y z) :
    (a *ᵣ b).name z := ⟨x,y,i,j,p⟩

theorem ac (h : a ≐ c) (g : b ≐ d) : a +ᵣ b ≐ c +ᵣ d := by
  rintro _ _ ⟨x,y,i,j,s⟩ ⟨u,v,k,l,t⟩
  exact (an_group w).single ((ag_rows w (h x u i k) (g y v j l) am_refl).mp s) t

theorem mc (h : a ≐ c) (g : b ≐ d) : a *ᵣ b ≐ c *ᵣ d := by
  rintro _ _ ⟨x,y,i,j,s⟩ ⟨u,v,k,l,t⟩
  exact am_congr w s t (h x u i k) (g y v j l)

theorem acomm (a b : Scalar w) : a +ᵣ b ≐ b +ᵣ a := by
  obtain ⟨z,x,y,i,j,s⟩ := (a +ᵣ b).total
  exact witness (plus i j s) (plus j i (an_swap w s)) am_refl

theorem mcomm (a b : Scalar w) : a *ᵣ b ≐ b *ᵣ a := by
  obtain ⟨z,x,y,i,j,s⟩ := (a *ᵣ b).total
  exact witness (times i j s) (times j i (aq_comm w s (b.axis j))) am_refl

theorem az (a : Scalar w) : zero w +ᵣ a ≐ a := by
  obtain ⟨x,i⟩ := a.total
  exact witness (plus (zero_rep w) i ((an_group w).reversible.toProbeSum.zero (ra_origin w) x).1) i am_refl

theorem mz (a : Scalar w) : zero w *ᵣ a ≐ zero w := by
  obtain ⟨x,i⟩ := a.total
  exact witness (times (zero_rep w) i am_zero_left) (zero_rep w) am_refl

theorem mu (a : Scalar w) : unit w *ᵣ a ≐ a := by
  obtain ⟨x,i⟩ := a.total
  exact witness (times (unit_rep w) i am_one_left) i am_refl

theorem za (a : Scalar w) : a +ᵣ zero w ≐ a := chain (acomm _ _) (az a)
theorem zm (a : Scalar w) : a *ᵣ zero w ≐ zero w := chain (mcomm _ _) (mz a)
theorem um (a : Scalar w) : a *ᵣ unit w ≐ a := chain (mcomm _ _) (mu a)

theorem aa (a b c : Scalar w) : a +ᵣ b +ᵣ c ≐ a +ᵣ (b +ᵣ c) := by
  obtain ⟨x,i⟩ := a.total
  obtain ⟨y,j⟩ := b.total
  obtain ⟨z,k⟩ := c.total
  have g := (an_group w).reversible.toProbeSum
  obtain ⟨p,h⟩ := g.total x y
  obtain ⟨q,r⟩ := g.total y z
  obtain ⟨u,s⟩ := g.total p z
  obtain ⟨v,t⟩ := g.total x q
  exact witness (plus (plus i j h) k s) (plus i (plus j k r) t) ((an_group w).assoc h r s t)

theorem ma (a b c : Scalar w) : a *ᵣ b *ᵣ c ≐ a *ᵣ (b *ᵣ c) := by
  obtain ⟨x,i⟩ := a.total
  obtain ⟨y,j⟩ := b.total
  obtain ⟨z,k⟩ := c.total
  obtain ⟨p,h,_⟩ := am_total w (a.axis i) y
  obtain ⟨q,r,_⟩ := am_total w (b.axis j) z
  obtain ⟨u,s,_⟩ := am_total w (am_closed w h (b.axis j)) z
  obtain ⟨v,t,_⟩ := am_total w (a.axis i) q
  exact witness (times (times i j h) k s) (times i (times j k r) t) (am_assoc w h r s t)

theorem distribute (a b c : Scalar w) : a *ᵣ (b +ᵣ c) ≐ a *ᵣ b +ᵣ a *ᵣ c := by
  obtain ⟨x,i⟩ := a.total
  obtain ⟨p,y,z,j,k,h⟩ := (b +ᵣ c).total
  obtain ⟨q,r,_⟩ := am_total w (a.axis i) y
  obtain ⟨u,s,_⟩ := am_total w (a.axis i) z
  obtain ⟨v,t,_⟩ := am_total w (a.axis i) p
  exact witness (times i (plus j k h) t)
    (plus (times i j r) (times i k s) (ag_distrib w h r s t)) am_refl

theorem exchange (a b c : Scalar w) : a *ᵣ (b *ᵣ c) ≐ b *ᵣ (a *ᵣ c) :=
  chain (rev (ma a b c)) (chain (mc (mcomm _ _) (refl c)) (ma _ _ _))

theorem medial (a b c d : Scalar w) :
    a +ᵣ b +ᵣ (c +ᵣ d) ≐ a +ᵣ c +ᵣ (b +ᵣ d) := by
  have swap := chain (rev (aa b c d)) (chain (ac (acomm b c) (refl d)) (aa c b d))
  exact chain (aa _ _ _) (chain (ac (refl a) swap) (rev (aa _ _ _)))

theorem add_cancel (h : a +ᵣ b ≐ a +ᵣ c) : b ≐ c := by
  obtain ⟨x,i⟩ := a.total
  intro y z j k
  have g := (an_group w).reversible.toProbeSum
  obtain ⟨u,p⟩ := g.total x y
  obtain ⟨v,q⟩ := g.total x z
  exact (an_group w).cancel p q (h u v (plus i j p) (plus i k q))

theorem mul_cancel (na : ¬ a ≐ zero w) (h : a *ᵣ b ≐ a *ᵣ c) : b ≐ c := by
  obtain ⟨x,i⟩ := a.total
  intro y z j k
  obtain ⟨u,p,_⟩ := am_total w (a.axis i) y
  obtain ⟨v,q,_⟩ := am_total w (a.axis i) z
  exact (am_cancel w (fun r => na (witness i (zero_rep w) r)) p q).mpr
    (h u v (times i j p) (times i k q))

theorem inverse (na : ¬ a ≐ zero w) : ∃ b, b *ᵣ a ≐ unit w := by
  obtain ⟨x,i⟩ := a.total
  obtain ⟨y,ay,_,_,_,p,_⟩ := am_inverse w (a.axis i) (fun r => na (witness i (zero_rep w) r))
  have j : (lit w y ay).name y := rfl
  exact ⟨_,witness (times j i p) (unit_rep w) am_refl⟩

theorem split_zero (a : Scalar w) : a ≐ zero w ∨ ¬ a ≐ zero w := by
  obtain ⟨x,i⟩ := a.total
  rcases ro_cases w x with h|h
  · exact .inl (witness i (zero_rep w) h)
  exact .inr (fun r => h (r _ _ i (zero_rep w)))

theorem nonzero (na : ¬ a ≐ zero w) (nb : ¬ b ≐ zero w) : ¬ a *ᵣ b ≐ zero w :=
  fun h => nb (mul_cancel na (chain h (rev (zm a))))

theorem restore (a b : Scalar w) : b +ᵣ (a -ᵣ b) ≐ a := by
  obtain ⟨z,x,y,i,j,h⟩ := (a -ᵣ b).total
  have k : (a -ᵣ b).name z := ⟨x,y,i,j,h⟩
  exact witness (plus j k h) i am_refl

theorem diff : a -ᵣ b ≐ c ↔ b +ᵣ c ≐ a :=
  ⟨fun h => chain (ac (refl b) (rev h)) (restore a b),
   fun h => add_cancel (chain (restore a b) (rev h))⟩

theorem sc (h : a ≐ c) (g : b ≐ d) : a -ᵣ b ≐ c -ᵣ d :=
  diff.mpr (chain (ac g (refl _)) (chain (restore c d) (rev h)))

theorem mul_sub (a b c : Scalar w) : a *ᵣ (b -ᵣ c) ≐ a *ᵣ b -ᵣ a *ᵣ c :=
  rev (diff.mpr (chain (rev (distribute _ _ _)) (mc (refl a) (restore b c))))

theorem sub_zero (a : Scalar w) : a -ᵣ zero w ≐ a := diff.mpr (az a)
theorem sub_eq (h : a ≐ b) : a -ᵣ b ≐ zero w := diff.mpr (chain (za b) (rev h))

variable {ι : Type} {I : ι → Prop} {H : (ι → X → Prop) → X → Prop}
variable {i j : ι}

/-- Finite sums are exactly the sums of the representing predicates. -/
def total (s : IndexSum Q o I H) (u : ι → Scalar w) : Scalar w where
  name := H (fun i => (u i).name)
  total := index_total w s (fun i _ => (u i).total)
  axis := fun h => index_axis w s (fun i _ _ => (u i).axis) h
  single := fun h k => index_single w s (fun i _ _ _ => (u i).single) h k

theorem by_insertion (s : IndexSum Q o I H)
    (C : ∀ S F, IndexSum Q o (ι:=ι) S F → Prop)
    (empty : C _ _ index_empty)
    (step : ∀ S F i (prev : IndexSum Q o S F) (fresh : ¬ S i),
      C S F prev → C _ _ (index_next prev fresh)) : C I H s := by
  have aux : ∃ r, C I H r := by
    refine s (fun S F => ∃ r, C S F r) ⟨_,empty⟩ ?_
    rintro S F i ⟨r,ih⟩ hi
    exact ⟨_,step S F i r hi ih⟩
  obtain ⟨_,h⟩ := aux
  exact h

theorem total_congr (s : IndexSum Q o I H) {u v : ι → Scalar w}
    (h : ∀ i, I i → u i ≐ v i) : total s u ≐ total s v := by
  refine by_insertion s (fun S _ r => (∀ i, S i → u i ≐ v i) →
    total r u ≐ total r v) (fun _ => refl (zero w)) ?_ h
  intro S F i prev fresh ih g
  exact ac (ih (fun j hj => g j (.inl hj))) (g i (.inr rfl))

theorem total_add (s : IndexSum Q o I H) (u v : ι → Scalar w) :
    total s (fun i => u i +ᵣ v i) ≐ total s u +ᵣ total s v := by
  refine by_insertion s (fun _ _ r => total r (fun i => u i +ᵣ v i) ≐
    total r u +ᵣ total r v) (rev (az (zero w))) ?_
  intro S F i prev fresh ih
  exact chain (ac ih (refl (u i +ᵣ v i))) (medial (total prev u) (total prev v) (u i) (v i))

theorem total_mul (s : IndexSum Q o I H) (a : Scalar w) (u : ι → Scalar w) :
    total s (fun i => a *ᵣ u i) ≐ a *ᵣ total s u := by
  refine by_insertion s (fun _ _ r => total r (fun i => a *ᵣ u i) ≐
    a *ᵣ total r u) (rev (zm a)) ?_
  intro S F i prev fresh ih
  exact chain (ac ih (refl (a *ᵣ u i))) (rev (distribute a (total prev u) (u i)))

theorem total_sub (s : IndexSum Q o I H) (u v : ι → Scalar w) :
    total s (fun i => u i -ᵣ v i) ≐ total s u -ᵣ total s v := by
  apply rev
  apply diff.mpr
  exact chain (rev (total_add s v (fun i => u i -ᵣ v i)))
    (total_congr s (fun i _ => restore (u i) (v i)))

theorem scan (s : IndexSum Q o I H) (u : ι → Scalar w) :
    (∀ i, I i → u i ≐ zero w) ∨ ∃ i, I i ∧ ¬ u i ≐ zero w := by
  refine s (fun S _ => (∀ i, S i → u i ≐ zero w) ∨ ∃ i, S i ∧ ¬ u i ≐ zero w)
    (.inl (fun _ h => h.elim)) ?_
  rintro S F i (all|⟨j,hj,nj⟩) _
  · rcases split_zero (u i) with z|n
    · exact .inl (fun j h => h.elim (all j) (fun eq => eq.symm ▸ z))
    exact .inr ⟨i,.inr rfl,n⟩
  exact .inr ⟨j,.inl hj,nj⟩

def product (s : IndexSum Q o I H) (A B : ι → ι → Scalar w) (i j : ι) :=
  total s (fun k => A i k *ᵣ B k j)

def trace (s : IndexSum Q o I H) (A : ι → ι → Scalar w) :=
  total s (fun i => A i i)

theorem product_names (s : IndexSum Q o I H) (A B : ι → ι → Scalar w) (i j : ι) (x : X) :
    (product s A B i j).name x ↔ IndexProduct Q e o H
      (fun i j => (A i j).name) (fun i j => (B i j).name) i j x := Iff.rfl

theorem row_eliminate (s : IndexSum Q o I H) (a b : Scalar w) (u v y : ι → Scalar w) :
    total s (fun k => (a *ᵣ u k -ᵣ b *ᵣ v k) *ᵣ y k) ≐
      a *ᵣ total s (fun k => u k *ᵣ y k) -ᵣ b *ᵣ total s (fun k => v k *ᵣ y k) := by
  have step (k : ι) : (a *ᵣ u k -ᵣ b *ᵣ v k) *ᵣ y k ≐
      a *ᵣ (u k *ᵣ y k) -ᵣ b *ᵣ (v k *ᵣ y k) := by
    have mov (r t : Scalar w) := chain (mcomm (y k) (r *ᵣ t)) (ma r t (y k))
    exact chain (mcomm _ _) (chain (mul_sub _ _ _) (sc (mov a (u k)) (mov b (v k))))
  exact chain (total_congr s (fun k _ => step k))
    (chain (total_sub s _ _) (sc (total_mul s _ _) (total_mul s _ _)))

theorem column_eliminate (s : IndexSum Q o I H) (a b : Scalar w) (u v y : ι → Scalar w) :
    total s (fun k => y k *ᵣ (a *ᵣ u k -ᵣ v k *ᵣ b)) ≐
      a *ᵣ total s (fun k => y k *ᵣ u k) -ᵣ b *ᵣ total s (fun k => y k *ᵣ v k) := by
  have step (k : ι) : y k *ᵣ (a *ᵣ u k -ᵣ v k *ᵣ b) ≐
      a *ᵣ (y k *ᵣ u k) -ᵣ b *ᵣ (y k *ᵣ v k) :=
    chain (mul_sub _ _ _) (sc (exchange _ _ _)
      (chain (rev (ma (y k) (v k) b)) (mcomm _ _)))
  exact chain (total_congr s (fun k _ => step k))
    (chain (total_sub s _ _) (sc (total_mul s _ _) (total_mul s _ _)))

def scaled (s : IndexSum Q o I H) (A : ι → ι → Scalar w) (d : Scalar w) :=
  ∀ i j, I i → I j → product s A A i j ≐ d *ᵣ A i j

/-- Remove a rank one term using any nonzero entry in row n.
    The column p need not be n. -/
def pivot (A : ι → ι → Scalar w) (n p i j : ι) :=
  A n p *ᵣ A i j -ᵣ A i p *ᵣ A n j

theorem pivot_row (A : ι → ι → Scalar w) (n p j : ι) :
    pivot A n p n j ≐ zero w := sub_eq (refl _)

theorem pivot_column (A : ι → ι → Scalar w) (n p i : ι) :
    pivot A n p i p ≐ zero w := sub_eq (mcomm _ _)

variable {s : IndexSum Q o I H} {A : ι → ι → Scalar w} {n p : ι}

/-- First multiply the eliminated matrix by the original matrix. -/
theorem pivot_right (sq : scaled s A d) (hn : I n) (p : ι) (hi : I i) (hj : I j) :
    product s (pivot A n p) A i j ≐ d *ᵣ pivot A n p i j := by
  have h := row_eliminate s (A n p) (A i p) (A i) (A n) (fun k => A k j)
  exact chain h (chain (sc
    (chain (mc (refl _) (sq i j hi hj)) (exchange _ _ _))
    (chain (mc (refl _) (sq n j hn hj)) (exchange _ _ _))) (rev (mul_sub _ _ _)))

theorem pivot_scaled (sq : scaled s A d) (hn : I n) (hp : I p) :
    scaled s (pivot A n p) (A n p *ᵣ d) := by
  intro i j hi hj
  have h := column_eliminate s (A n p) (A n j) (fun k => A k j) (fun k => A k p)
    (pivot A n p i)
  have van := chain (pivot_right sq hn p hi hp)
    (chain (mc (refl d) (pivot_column A n p i)) (zm d))
  exact chain h (chain (sc
    (chain (mc (refl _) (pivot_right sq hn p hi hj)) (rev (ma _ _ _)))
    (chain (mc (refl _) van) (zm _))) (sub_zero _))

theorem pivot_trace (sq : scaled s A d) (hn : I n) (hp : I p) :
    trace s (pivot A n p) ≐ A n p *ᵣ (trace s A -ᵣ d) := by
  have diag := total_sub s (fun i => A n p *ᵣ A i i) (fun i => A i p *ᵣ A n i)
  have rc := chain (total_congr s (fun i _ => mcomm (A i p) (A n i)))
    (chain (sq n p hn hp) (mcomm _ _))
  exact chain diag (chain (sc (total_mul s _ _) rc) (rev (mul_sub _ _ _)))

theorem drop_row (fresh : ¬ I n) (sq : scaled (index_next s fresh) A d)
    (row : ∀ j, I j ∨ j = n → A n j ≐ zero w) :
    scaled s A d ∧ trace (index_next s fresh) A ≐ trace s A := by
  constructor
  · intro i j hi hj
    have z := chain (mc (refl (A i n)) (row j (.inl hj))) (zm _)
    exact chain (rev (chain (ac (refl (product s A A i j)) z) (za _)))
      (sq i j (.inl hi) (.inl hj))
  exact chain (ac (refl (trace s A)) (row n (.inr rfl))) (za _)

/-- Counts start at the recovered blank and use the recovered successor. -/
def counted (m : Scalar w) := ∃ x, m.name x ∧ rc_count Q e o x

theorem count_zero (w : rw_marked Q e o f M D P) : counted (zero w) :=
  ⟨o,zero_rep w,rc_null am_refl⟩

theorem successor (h : counted a) :
    counted (a +ᵣ unit w) ∧ ¬ a +ᵣ unit w ≐ zero w := by
  obtain ⟨x,i,hx⟩ := h
  obtain ⟨y,r⟩ := (an_group w).reversible.toProbeSum.total x e
  have name := plus i (unit_rep w) r
  exact ⟨⟨y,name,rc_succ hx r⟩,fun z => roc_live w hx r (z y o name (zero_rep w))⟩

theorem twice_counted (h : counted a) : counted (a +ᵣ a) := by
  obtain ⟨x,i,hx⟩ := h
  obtain ⟨y,r⟩ := (an_group w).reversible.toProbeSum.total x x
  exact ⟨y,plus i i r,count_add w hx hx r⟩

/-- For A² = d A, the trace is a recovered count times d. The proof
    works even at d = 0. Only the chosen pivot must be nonzero. -/
theorem scaled_trace (sq : scaled s A d) : ∃ m, counted m ∧ trace s A ≐ d *ᵣ m := by
  refine by_insertion s (fun _ _ r => ∀ (B : ι → ι → Scalar w) (c : Scalar w),
    scaled r B c → ∃ m, counted m ∧ trace r B ≐ c *ᵣ m) ?_ ?_ A d sq
  · intro B c _
    exact ⟨zero w,count_zero w,rev (zm c)⟩
  intro S F n prev fresh ih B c h
  have hn : S n ∨ n = n := .inr rfl
  rcases scan (index_next prev fresh) (B n) with row|⟨p,hp,live⟩
  · obtain ⟨small,same⟩ := drop_row fresh h row
    obtain ⟨m,cm,tr⟩ := ih B c small
    exact ⟨m,cm,chain same tr⟩
  have next := pivot_scaled h hn hp
  obtain ⟨small,same⟩ := drop_row fresh next (fun j _ => pivot_row B n p j)
  obtain ⟨m,cm,tr⟩ := ih _ _ small
  have subtracted := mul_cancel live
    (chain (rev (pivot_trace h hn hp)) (chain same (chain tr (ma _ _ _))))
  have back := diff.mp subtracted
  exact ⟨m +ᵣ unit w,(successor cm).1,chain (rev back)
    (chain (acomm _ _) (chain (ac (refl _) (rev (um c))) (rev (distribute _ _ _))))⟩

/-- A² = −2 tr(A) A forces zero trace, by nonvanishing of 2m+1. -/
theorem trace_obstruction (sq : scaled s A d)
    (balance : (trace s A +ᵣ trace s A) +ᵣ d ≐ zero w) : trace s A ≐ zero w := by
  obtain ⟨m,cm,tr⟩ := scaled_trace sq
  have odd := (successor (twice_counted cm)).2
  have vanish := chain (distribute d (m +ᵣ m) (unit w))
    (chain (ac (chain (distribute d m m) (ac (rev tr) (rev tr))) (um d)) balance)
  have dz := mul_cancel odd (chain (mcomm _ _) (chain vanish (rev (zm _))))
  exact chain tr (chain (mc dz (refl m)) (mz m))

/-- Equality of two labels on the enumerated support can be resolved
    propositionally. This uses freshness at each insertion. -/
theorem labels (s : IndexSum Q o I H) : ∀ i j, I i → I j → i = j ∨ i ≠ j := by
  refine s (fun S _ => ∀ i j, S i → S j → i = j ∨ i ≠ j)
    (fun _ _ h => h.elim) ?_
  rintro S F n ih fresh i j (hi|rfl) (hj|rfl)
  · exact ih i j hi hj
  · exact .inr (fun h => fresh (h ▸ hi))
  · exact .inr (fun h => fresh (h.symm ▸ hj))
  exact .inl rfl

theorem total_zero (s : IndexSum Q o I H) (u : ι → Scalar w)
    (z : ∀ j, I j → u j ≐ zero w) : total s u ≐ zero w := by
  refine by_insertion s (fun S _ r => (∀ j, S j → u j ≐ zero w) → total r u ≐ zero w)
    (fun _ => refl (zero w)) ?_ z
  intro S F n prev fresh ih h
  exact chain (ac (ih (fun j hj => h j (.inl hj))) (h n (.inr rfl))) (az _)

theorem total_pick (s : IndexSum Q o I H) (u : ι → Scalar w) (hi : I i)
    (z : ∀ j, I j → j ≠ i → u j ≐ zero w) : total s u ≐ u i := by
  refine by_insertion s (fun S _ r => S i → (∀ j, S j → j ≠ i → u j ≐ zero w) →
    total r u ≐ u i) (fun h => h.elim) ?_ hi z
  rintro S F n prev fresh ih (h|rfl) vanish
  · have nz := vanish n (.inr rfl) (fun r => fresh (r.symm ▸ h))
    exact chain (ac (ih h (fun j hj => vanish j (.inl hj))) nz) (za _)
  have old := total_zero prev u (fun j hj =>
    vanish j (.inl hj) (fun r => fresh (r ▸ hj)))
  exact chain (ac old (refl _)) (az _)

/-- Coverage is pointwise. Requiring the support predicate itself
    to be equal to the constant True would lose ordinary enumerations. -/
def enumeration (Q : X → X → Prop) (o : X) (I : ι → Prop)
    (H : (ι → X → Prop) → X → Prop) := IndexSum Q o I H ∧ ∀ i, I i

variable {all : enumeration Q o I H}

/-- The identity matrix needs no external equality decision. -/
def delta (w : rw_marked Q e o f M D P) (all : enumeration Q o I H)
    (i j : ι) : Scalar w where
  name x := (i = j ∧ x = e) ∨ (i ≠ j ∧ x = o)
  total := by
    rcases labels all.1 i j (all.2 i) (all.2 j) with h|h
    · exact ⟨e,.inl ⟨h,rfl⟩⟩
    exact ⟨o,.inr ⟨h,rfl⟩⟩
  axis := by
    rintro x (⟨_,p⟩|⟨_,p⟩)
    · exact p.symm ▸ (am_unit (Q:=Q) (e:=e))
    exact p.symm ▸ am_null w
  single := by
    rintro x y (⟨h,p⟩|⟨h,p⟩) (⟨g,q⟩|⟨g,q⟩)
    · exact fun t => Iff.of_eq (congrArg (fun u => Q u t) (p.trans q.symm))
    · exact (g h).elim
    · exact (h g).elim
    exact fun t => Iff.of_eq (congrArg (fun u => Q u t) (p.trans q.symm))

theorem diagonal (w : rw_marked Q e o f M D P) (all : enumeration Q o I H)
    (i : ι) : delta w all i i ≐ unit w := by
  have entry : (delta w all i i).name e := .inl ⟨rfl,rfl⟩
  exact witness entry (unit_rep w) am_refl

theorem off (w : rw_marked Q e o f M D P) (all : enumeration Q o I H)
    (h : i ≠ j) : delta w all i j ≐ zero w := by
  have entry : (delta w all i j).name o := .inr ⟨h,rfl⟩
  exact witness entry (zero_rep w) am_refl

def shift (all : enumeration Q o I H)
    (A : ι → ι → Scalar w) (t : Scalar w) (i j : ι) :=
  A i j +ᵣ t *ᵣ delta w all i j

theorem row_shift (all : enumeration Q o I H)
    (A B : ι → ι → Scalar w) (t : Scalar w) (i j : ι) :
    product all.1 (shift all A t) B i j ≐ product all.1 A B i j +ᵣ t *ᵣ B i j := by
  let u := fun k => (t *ᵣ delta w all i k) *ᵣ B k j
  have pick : total all.1 u ≐ u i := by
    apply total_pick all.1 u (all.2 i)
    intro k _ ne
    have z := chain (mc (refl t) (off w all (fun h => ne h.symm))) (zm t)
    exact chain (mc z (refl _)) (mz _)
  have value := chain pick (mc (chain (mc (refl t) (diagonal w all i)) (um t)) (refl _))
  have step (k : ι) : shift all A t i k *ᵣ B k j ≐ A i k *ᵣ B k j +ᵣ u k :=
    chain (mcomm _ _) (chain (distribute _ _ _) (ac (mcomm _ _) (mcomm _ _)))
  exact chain (total_congr all.1 (fun k _ => step k))
    (chain (total_add all.1 _ _) (ac (refl _) value))

theorem column_shift (all : enumeration Q o I H)
    (A B : ι → ι → Scalar w) (t : Scalar w) (i j : ι) :
    product all.1 A (shift all B t) i j ≐ product all.1 A B i j +ᵣ t *ᵣ A i j := by
  let u := fun k => A i k *ᵣ (t *ᵣ delta w all k j)
  have pick : total all.1 u ≐ u j := by
    apply total_pick all.1 u (all.2 j)
    intro k _ ne
    have z := chain (mc (refl t) (off w all ne)) (zm t)
    exact chain (mc (refl _) z) (zm _)
  have value := chain pick (chain (mc (refl _)
    (chain (mc (refl t) (diagonal w all j)) (um t))) (mcomm _ _))
  exact chain (total_congr all.1 (fun k _ => distribute (A i k) (B k j) (t *ᵣ delta w all k j)))
    (chain (total_add all.1 _ _) (ac (refl _) value))

theorem add_mul (a b c : Scalar w) : (a +ᵣ b) *ᵣ c ≐ a *ᵣ c +ᵣ b *ᵣ c :=
  chain (mcomm _ _) (chain (distribute _ _ _) (ac (mcomm _ _) (mcomm _ _)))

theorem sub_mul (a b c : Scalar w) : (a -ᵣ b) *ᵣ c ≐ a *ᵣ c -ᵣ b *ᵣ c :=
  chain (mcomm _ _) (chain (mul_sub _ _ _) (sc (mcomm _ _) (mcomm _ _)))

theorem expand (all : enumeration Q o I H)
    (A : ι → ι → Scalar w) (t : Scalar w) (i j : ι) :
    product all.1 (shift all A t) (shift all A t) i j ≐
    (product all.1 A A i j +ᵣ (t +ᵣ t) *ᵣ A i j) +ᵣ (t *ᵣ t) *ᵣ delta w all i j := by
  let p := product all.1 A A i j
  let v := t *ᵣ A i j
  let z := t *ᵣ t *ᵣ delta w all i j
  have r : t *ᵣ shift all A t i j ≐ v +ᵣ z :=
    chain (distribute _ _ _) (ac (refl _) (rev (ma _ _ _)))
  have l : p +ᵣ v +ᵣ v ≐ p +ᵣ (t +ᵣ t) *ᵣ A i j :=
    chain (aa p v v) (ac (refl _) (rev (add_mul _ _ _)))
  exact chain (row_shift all A (shift all A t) t i j)
    (chain (ac (column_shift all A A t i j) r)
      (chain (rev (aa (p +ᵣ v) v z)) (ac l (refl z))))

/-- The shifted equation is stated as an actual square of matrices. -/
def quadratic (all : enumeration Q o I H)
    (A : ι → ι → Scalar w) (κ : Scalar w) :=
  let B := shift all A (trace all.1 A)
  ∀ i j, product all.1 B B i j ≐ κ *ᵣ delta w all i j

variable {κ : Scalar w}

theorem reduced (q : quadratic all A κ) (i j : ι) :
    let t := trace all.1 A
    product all.1 A A i j +ᵣ (t +ᵣ t) *ᵣ A i j ≐ (κ -ᵣ t *ᵣ t) *ᵣ delta w all i j := by
  intro t
  have shifted := chain (rev (expand all A t i j)) (q i j)
  exact rev (chain (sub_mul _ _ _) (diff.mpr (chain (acomm _ _) shifted)))

theorem denominator (q : quadratic all A κ) (live : ¬ κ ≐ zero w) :
    ¬ (κ -ᵣ trace all.1 A *ᵣ trace all.1 A) ≐ zero w := by
  intro vanish
  let t := trace all.1 A
  let d := zero w -ᵣ (t +ᵣ t)
  have sq : scaled all.1 A d := by
    intro i j _ _
    have z := chain (reduced q i j)
      (chain (mc vanish (refl (delta w all i j))) (mz _))
    exact rev (chain (sub_mul _ _ _) (diff.mpr
      (chain (acomm _ _) (chain z (rev (mz (A i j)))))))
  have tz := trace_obstruction sq (restore (zero w) (t +ᵣ t))
  have tt := chain (rev (diff.mp vanish)) (za (t *ᵣ t))
  exact live (chain tt (chain (mc tz (refl t)) (mz _)))

def scale (b : Scalar w) (A : ι → ι → Scalar w) (i j : ι) := b *ᵣ A i j

theorem scale_left (s : IndexSum Q o I H) (b : Scalar w) (A B : ι → ι → Scalar w) (i j : ι) :
    product s (scale b A) B i j ≐ b *ᵣ product s A B i j :=
  chain (total_congr s (fun k _ => ma b (A i k) (B k j))) (total_mul s _ _)

theorem scale_right (s : IndexSum Q o I H) (b : Scalar w) (A B : ι → ι → Scalar w) (i j : ι) :
    product s A (scale b B) i j ≐ b *ᵣ product s A B i j :=
  chain (total_congr s (fun k _ => exchange (A i k) b (B k j))) (total_mul s _ _)

/-- Both products are the identity, with the same inverse matrix. -/
def two_sided (all : enumeration Q o I H) (A B : ι → ι → Scalar w) :=
  ∀ i j, product all.1 A B i j ≐ delta w all i j ∧ product all.1 B A i j ≐ delta w all i j

/-- The reciprocal b and the matrix b(A + 2tI) are constructed
    using only operations on the axis. -/
theorem resolvent (q : quadratic all A κ) (live : ¬ κ ≐ zero w) :
    let t := trace all.1 A
    ∃ b : Scalar w, b *ᵣ (κ -ᵣ t *ᵣ t) ≐ unit w ∧
      two_sided all A (scale b (shift all A (t +ᵣ t))) := by
  intro t
  obtain ⟨b,inv⟩ := inverse (denominator q live)
  refine ⟨b,inv,?_⟩
  intro i j
  have scaled_entry := chain (mc (refl b) (reduced q i j))
    (chain (rev (ma _ _ _)) (chain (mc inv (refl _)) (mu _)))
  exact ⟨chain (scale_right _ _ _ _ _ _)
      (chain (mc (refl b) (column_shift all A A (t +ᵣ t) i j)) scaled_entry),
    chain (scale_left _ _ _ _ _ _)
      (chain (mc (refl b) (row_shift all A A (t +ᵣ t) i j)) scaled_entry)⟩

/-- Manuscript assertion 305, on the recovered scalar axis. -/
theorem nonsingular (q : quadratic all A κ) (live : ¬ κ ≐ zero w) :
    ∃ B, two_sided all A B := by
  obtain ⟨_,_,h⟩ := resolvent q live
  exact ⟨_,h⟩

/-- A duplicate-free list gives a sum whose support is exactly
    the labels in the list, without function or propositional extensionality. -/
theorem list_support (Q : X → X → Prop) (o : X) (l : List ι) (nodup : l.Nodup) :
    ∃ (J : ι → Prop), ∃ F, IndexSum Q o J F ∧ ∀ i, J i ↔ List.Mem i l := by
  induction l with
  | nil =>
    refine ⟨_,_,index_empty,fun i => ⟨fun h => h.elim,?_⟩⟩
    intro h
    cases h
  | cons a l ih =>
    cases nodup with
    | cons sep tail =>
      obtain ⟨J,F,sum,cover⟩ := ih tail
      have fresh : ¬ J a := fun h => sep a ((cover a).mp h) rfl
      refine ⟨_,_,index_next sum fresh,?_⟩
      intro i
      constructor
      · rintro (h|rfl)
        · exact .tail a ((cover i).mp h)
        exact .head _
      intro h
      cases h with
      | head => exact .inr rfl
      | tail _ p => exact .inl ((cover i).mpr p)

theorem list_enumeration (Q : X → X → Prop) (o : X) (l : List ι)
    (nodup : l.Nodup) (covers : ∀ i, List.Mem i l) :
    ∃ (J : ι → Prop), ∃ F, enumeration Q o J F := by
  obtain ⟨J,F,sum,cover⟩ := list_support Q o l nodup
  exact ⟨J,F,sum,fun i => (cover i).mpr (covers i)⟩

/-- For the usual labels Fin n, insert the indices in order. Nat
    specifies the size here and is never used for scalar arithmetic. -/
theorem initial (Q : X → X → Prop) (o : X) (n k : Nat) (hk : k ≤ n) :
    ∃ J : Fin n → Prop, ∃ F, IndexSum Q o J F ∧ ∀ i, J i ↔ i.val < k := by
  induction k with
  | zero =>
    exact ⟨_,_,index_empty,fun i => ⟨fun h => h.elim,Nat.not_lt_zero i.val⟩⟩
  | succ k ih =>
    let a : Fin n := ⟨k,hk⟩
    obtain ⟨J,F,r,h⟩ := ih (Nat.le_of_succ_le hk)
    have fresh : ¬ J a := fun g => Nat.lt_irrefl k ((h a).mp g)
    refine ⟨_,_,index_next r fresh,?_⟩
    intro i
    constructor
    · rintro (hi|rfl)
      · exact Nat.lt_succ_of_lt ((h i).mp hi)
      exact Nat.lt_succ_self _
    intro hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|eq
    · exact .inl ((h i).mpr lt)
    exact .inr (Fin.ext eq)

theorem every_size (Q : X → X → Prop) (o : X) (n : Nat) :
    ∃ J : Fin n → Prop, ∃ F, enumeration Q o J F := by
  obtain ⟨J,F,r,h⟩ := initial Q o n n (Nat.le_refl n)
  exact ⟨J,F,r,fun i => (h i).mpr i.isLt⟩

theorem identity_product (w : rw_marked Q e o f M D P) (all : enumeration Q o I H)
    (A : ι → ι → Scalar w) (i j : ι) :
    product all.1 (delta w all) A i j ≐ A i j := by
  let u := fun k => delta w all i k *ᵣ A k j
  have pick : total all.1 u ≐ u i := by
    apply total_pick all.1 u (all.2 i)
    intro k _ ne
    exact chain (mc (off w all (fun h => ne h.symm)) (refl _)) (mz _)
  exact chain pick (chain (mc (diagonal w all i) (refl _)) (mu _))

theorem identity_trace (w : rw_marked Q e o f M D P) (all : enumeration Q o I H) :
    counted (trace all.1 (delta w all)) := by
  let u := fun i => delta w all i i
  refine by_insertion all.1 (fun _ _ r => counted (total r u)) (count_zero w) ?_
  rintro S F i prev fresh ⟨x,h,hx⟩
  have name : (u i).name e := .inl ⟨rfl,rfl⟩
  obtain ⟨y,r⟩ := (an_group w).reversible.toProbeSum.total x e
  exact ⟨y,plus h name r,rc_succ hx r⟩

/-- For every size the identity matrix satisfies the premise with
    κ = (tr(I) + 1)². This includes size zero. -/
theorem identity_example (w : rw_marked Q e o f M D P) (all : enumeration Q o I H) :
    ∃ κ, quadratic all (delta w all) κ ∧ ¬ κ ≐ zero w := by
  let D := delta w all
  let t := trace all.1 D
  let r := t +ᵣ unit w
  have live := (successor (identity_trace w all)).2
  refine ⟨r *ᵣ r,?_,nonzero live live⟩
  have part (i j : ι) : shift all D t i j ≐ scale r D i j :=
    chain (acomm _ _) (chain (ac (refl _) (rev (mu _))) (rev (add_mul _ _ _)))
  intro i j
  have same : product all.1 (shift all D t) (shift all D t) i j ≐
      product all.1 (scale r D) (scale r D) i j :=
    total_congr all.1 (fun k _ => mc (part i k) (part k j))
  have right := chain (scale_right all.1 r D D i j)
    (mc (refl r) (identity_product w all D i j))
  exact chain same (chain (scale_left all.1 r D (scale r D) i j)
    (chain (mc (refl r) right) (rev (ma _ _ _))))

/-- Every ordinary square size is available. Every enumeration admits
    examples and the inverse theorem for arbitrary entries. -/
def inverse_laws (w : rw_marked Q e o f M D P) :=
  (∀ n : Nat, ∃ J : Fin n → Prop, ∃ F, enumeration Q o J F) ∧
  ∀ (ι : Type) (I : ι → Prop) H (all : enumeration Q o I H),
    (∃ κ, quadratic all (delta w all) κ ∧ ¬ κ ≐ zero w) ∧
    ∀ (A : ι → ι → Scalar w) (κ : Scalar w), quadratic all A κ → ¬ κ ≐ zero w →
      let t := trace all.1 A
      (¬ (κ -ᵣ t *ᵣ t) ≐ zero w) ∧
      (∃ b, b *ᵣ (κ -ᵣ t *ᵣ t) ≐ unit w ∧ two_sided all A (scale b (shift all A (t +ᵣ t)))) ∧
      ∃ B, two_sided all A B

theorem inverse_all (w : rw_marked Q e o f M D P) : inverse_laws w :=
  ⟨every_size Q o,fun _ _ _ r => ⟨identity_example w r,
    fun _ _ q live => ⟨denominator q live,resolvent q live,nonsingular q live⟩⟩⟩

/-- The two graphs yield their own axis and record the full theorem.
    This direction takes no return equation as a premise. -/
theorem from_solution {K L : X → X → X → Prop} (sol : rax_solution Q e K L) :
    ∃ o f M D P, ∃ w : rw_marked Q e o f M D P, Origin Q o ∧
      inverse_laws w ∧ hs_member K L (inverse_laws w) := by
  obtain ⟨o,f,M,D,P,w,_⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have laws := inverse_all w
  exact ⟨o,f,M,D,P,w,ra_origin w,laws,(hs_member_rule sol _).mp laws⟩

/-- No frame, scalar operations, trace balance or spectral basis is
    supplied. The same two cubic graphs record the input and the
    inverse laws, at every recovered unit. -/
theorem selected_inverse (h : (∃ x y, Q x y) ∧
    ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A z i → B x j → H i u → G v j → Q u v)) :
    (∃ e, Q e e) ∧
    ∀ e, Q e e →
    let K := PathCompact Q e
    let L := PathPartner Q e
    rax_solution Q e K L ∧
    ∃ o f M D P, ∃ w : rw_marked Q e o f M D P, Origin Q o ∧ inverse_laws w ∧
      hs_member K L ((∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A z i → B x j → H i u → G v j → Q u v)) ∧
      inverse_laws w) := by
  obtain ⟨mark,each⟩ := opposed_inputs h
  refine ⟨mark,?_⟩
  intro e ee K L
  obtain ⟨_,_,_,s⟩ := normalize_criterion.mpr (each e ee)
  have sol : rax_solution Q e K L := (incidence_equation s).1
  obtain ⟨o,f,M,D,P,w,blank,laws,_⟩ := from_solution sol
  have ret := opposed_all (axisread_criterion.mp ⟨e,K,L,ee,sol⟩).2
  exact ⟨sol,o,f,M,D,P,w,blank,laws,(hs_member_rule sol _).mp ⟨ret,laws⟩⟩

/-- A closed realization with genuine instances at every size. -/
theorem closed_inverse :
    ∃ (X : Type) (Q : X → X → Prop), ∃ e o f M D P, ∃ w : rw_marked Q e o f M D P,
      Q e e ∧ Origin Q o ∧ rax_solution Q e (PathCompact Q e) (PathPartner Q e) ∧
      inverse_laws w ∧ hs_member (PathCompact Q e) (PathPartner Q e) (inverse_laws w) := by
  obtain ⟨X,Q,live,ret,_⟩ := opposed_exists
  obtain ⟨⟨e,ee⟩,each⟩ := selected_inverse ⟨live,ret⟩
  obtain ⟨sol,o,f,M,D,P,w,blank,laws,_⟩ := each e ee
  exact ⟨X,Q,e,o,f,M,D,P,w,ee,blank,sol,laws,(hs_member_rule sol _).mp laws⟩

#print axioms Scalar
#print axioms eqv
#print axioms witness
#print axioms refl
#print axioms rev
#print axioms chain
#print axioms lit
#print axioms zero
#print axioms unit
#print axioms zero_rep
#print axioms unit_rep
#print axioms add
#print axioms mul
#print axioms sub
#print axioms plus
#print axioms times
#print axioms ac
#print axioms mc
#print axioms acomm
#print axioms mcomm
#print axioms az
#print axioms mz
#print axioms mu
#print axioms za
#print axioms zm
#print axioms um
#print axioms aa
#print axioms ma
#print axioms distribute
#print axioms exchange
#print axioms medial
#print axioms add_cancel
#print axioms mul_cancel
#print axioms inverse
#print axioms split_zero
#print axioms nonzero
#print axioms restore
#print axioms diff
#print axioms sc
#print axioms mul_sub
#print axioms sub_zero
#print axioms sub_eq
#print axioms total
#print axioms by_insertion
#print axioms total_congr
#print axioms total_add
#print axioms total_mul
#print axioms total_sub
#print axioms scan
#print axioms product
#print axioms trace
#print axioms product_names
#print axioms row_eliminate
#print axioms column_eliminate
#print axioms scaled
#print axioms pivot
#print axioms pivot_row
#print axioms pivot_column
#print axioms pivot_right
#print axioms pivot_scaled
#print axioms pivot_trace
#print axioms drop_row
#print axioms counted
#print axioms count_zero
#print axioms successor
#print axioms twice_counted
#print axioms scaled_trace
#print axioms trace_obstruction
#print axioms labels
#print axioms total_zero
#print axioms total_pick
#print axioms enumeration
#print axioms delta
#print axioms diagonal
#print axioms off
#print axioms shift
#print axioms row_shift
#print axioms column_shift
#print axioms add_mul
#print axioms sub_mul
#print axioms expand
#print axioms quadratic
#print axioms reduced
#print axioms denominator
#print axioms scale
#print axioms scale_left
#print axioms scale_right
#print axioms two_sided
#print axioms resolvent
#print axioms nonsingular
#print axioms list_support
#print axioms list_enumeration
#print axioms initial
#print axioms every_size
#print axioms identity_product
#print axioms identity_trace
#print axioms identity_example
#print axioms inverse_laws
#print axioms inverse_all
#print axioms from_solution
#print axioms selected_inverse
#print axioms closed_inverse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.TracePivot
