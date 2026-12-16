import ReturnOrderBase

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}

/-- The least domain of rows containing zero and closed under adding
    the unit. It includes every representative of the zero row. -/
def rc_count (Q : X → X → Prop) (e o x : X) :=
  ∀ S : X → Prop, (∀ a, SameRow Q a o → S a) →
    (∀ a b, S a → IntrinsicSum Q a e b → S b) → S x

theorem rc_null (r : SameRow Q a o) : rc_count Q e o a :=
  fun _ zero _ => zero a r

theorem rc_zero : rc_count Q e o o := rc_null am_refl

theorem rc_succ (h : rc_count Q e o a) (s : IntrinsicSum Q a e b) :
    rc_count Q e o b := fun S zero step => step a b (h S zero step) s

/-- The step can use membership of its input as well as the induction
    hypothesis. Nothing is required of the predicate outside the domain. -/
theorem rc_induct (h : rc_count Q e o x) (S : X → Prop)
    (zero : ∀ a, SameRow Q a o → S a)
    (step : ∀ a b, rc_count Q e o a → S a → IntrinsicSum Q a e b → S b) : S x :=
  (h (fun a => rc_count Q e o a ∧ S a)
    (fun a r => ⟨rc_null r,zero a r⟩)
    (fun a b p s => ⟨rc_succ p.1 s,step a b p.1 p.2 s⟩)).2

theorem rc_cases (h : rc_count Q e o a) :
    SameRow Q a o ∨ ∃ x, rc_count Q e o x ∧ IntrinsicSum Q x e a :=
  rc_induct h (fun b => SameRow Q b o ∨ ∃ x, rc_count Q e o x ∧ IntrinsicSum Q x e b)
    (fun _ r => .inl r) (fun x _ hx _ s => .inr ⟨x,hx,s⟩)

theorem rc_move (w : rw_marked Q e o f M D P) (h : rc_count Q e o a)
    (r : SameRow Q a b) : rc_count Q e o b := by
  rcases rc_cases h with ao|⟨x,hx,s⟩
  · exact rc_null (am_trans (am_rev r) ao)
  exact rc_succ hx ((ag_rows w am_refl am_refl r).mp s)

theorem rc_one (w : rw_marked Q e o f M D P) : rc_count Q e o e :=
  rc_succ rc_zero (((an_group w).reversible.zero (ra_origin w) e).1)

theorem rc_self (w : rw_marked Q e o f M D P) (h : rc_count Q e o a) :
    am_star Q e o a a :=
  h (fun x => am_star Q e o x x)
    (fun _ r => am_star_move w am_star_zero (am_rev r) (am_rev r))
    (fun _ _ p s => ap_star_add w p am_star_one s s)

theorem rc_axis (w : rw_marked Q e o f M D P) (h : rc_count Q e o a) :
    Aligned Q e a := am_star_axis w (rc_self w h)

theorem rc_injective (w : rw_marked Q e o f M D P)
    (s : IntrinsicSum Q a e x) (t : IntrinsicSum Q b e y) (row : SameRow Q x y) :
    SameRow Q a b := (an_group w).cancel (an_swap w s) (an_swap w t) row

/-- Successor preserves and reflects equality of rows. -/
theorem rc_successor (w : rw_marked Q e o f M D P) (h : rc_count Q e o a) :
    ∃ x, rc_count Q e o x ∧ IntrinsicSum Q a e x ∧
      ∀ b y, IntrinsicSum Q b e y → (SameRow Q a b ↔ SameRow Q x y) := by
  obtain ⟨x,s⟩ := (an_group w).reversible.total a e
  exact ⟨x,rc_succ h s,s,fun _ _ t => ⟨fun r =>
    (an_group w).single ((ag_rows w r am_refl am_refl).mp s) t,rc_injective w s t⟩⟩

/-- The recursion equation x + (a + 1) = (x + a) + 1 holds on names. -/
theorem rc_add_step (w : rw_marked Q e o f M D P)
    (s : IntrinsicSum Q a e b) (p : IntrinsicSum Q x a y) :
    IntrinsicSum Q x b z ↔ IntrinsicSum Q y e z := by
  refine ⟨?_,az_rotate w p s⟩
  intro t
  have g := an_group w
  obtain ⟨u,r⟩ := g.reversible.total y e
  exact (ag_rows w am_refl am_refl (g.assoc p s r t)).mp r

/-- The recursion equation x(a + 1) = xa + x also holds on names. -/
theorem rc_mul_step (w : rw_marked Q e o f M D P)
    (s : IntrinsicSum Q a e b) (m : am_mul Q e o x a y) :
    am_mul Q e o x b z ↔ IntrinsicSum Q y x z := by
  have rx := ad_axis w m
  have step {u} (n : am_mul Q e o x b u) := ag_distrib w s m (am_one_right w rx) n
  refine ⟨step,?_⟩
  intro t
  obtain ⟨u,n,_⟩ := am_total w rx b
  exact am_move w n am_refl am_refl ((an_group w).single (step n) t)

theorem rc_add (w : rw_marked Q e o f M D P) (hx : rc_count Q e o x)
    (hy : rc_count Q e o y) (s : IntrinsicSum Q x y z) : rc_count Q e o z := by
  have g := an_group w
  refine hy (fun b => ∀ u, IntrinsicSum Q x b u → rc_count Q e o u) ?_ ?_ z s
  · intro a ao u xu
    exact rc_move w hx (g.single (g.reversible.zero g.origin x).2
      ((ag_rows w am_refl ao am_refl).mp xu))
  intro a b ih step u xu
  obtain ⟨v,xv⟩ := g.reversible.total x a
  exact rc_succ (ih v xv) ((rc_add_step w step xv).mp xu)

theorem rc_mul (w : rw_marked Q e o f M D P) (hx : rc_count Q e o x)
    (hy : rc_count Q e o y) (m : am_mul Q e o x y z) : rc_count Q e o z := by
  refine hy (fun b => ∀ u, am_mul Q e o x b u → rc_count Q e o u) ?_ ?_ z m
  · intro a ao u n
    exact rc_null ((am_zero w n).mpr (.inr ao))
  intro a b ih step u n
  obtain ⟨v,xv,_⟩ := am_total w (rc_axis w hx) a
  exact rc_add w (ih v xv) hx ((rc_mul_step w step xv).mp n)

theorem rc_add_zero (w : rw_marked Q e o f M D P) (r : SameRow Q a o) :
    IntrinsicSum Q x a y ↔ SameRow Q x y := by
  have g := an_group w
  have s := (ag_rows w am_refl r am_refl).mpr (g.reversible.zero g.origin x).2
  exact ⟨fun t => g.single s t,fun xy => (ag_rows w am_refl am_refl xy).mp s⟩

theorem rc_mul_zero (w : rw_marked Q e o f M D P) (rx : Aligned Q e x)
    (r : SameRow Q a o) : am_mul Q e o x a y ↔ SameRow Q y o :=
  ⟨fun m => (am_zero w m).mpr (.inr r),
    fun yo => am_move w (am_zero_right w rx) am_refl (am_rev r) (am_rev yo)⟩

theorem rc_total (w : rw_marked Q e o f M D P) (hx : rc_count Q e o x)
    (hy : rc_count Q e o y) :
    (∃ z, rc_count Q e o z ∧ IntrinsicSum Q x y z ∧
      ∀ u, IntrinsicSum Q x y u → SameRow Q u z) ∧
    (∃ z, rc_count Q e o z ∧ am_mul Q e o x y z ∧
      ∀ u, am_mul Q e o x y u → SameRow Q u z) := by
  obtain ⟨a,_,s,unique⟩ := ah_sum w (rc_axis w hx) (rc_axis w hy)
  obtain ⟨b,m,single⟩ := am_total w (rc_axis w hx) y
  exact ⟨⟨a,rc_add w hx hy s,s,unique⟩,⟨b,rc_mul w hx hy m,m,single⟩⟩

/-- Two generated rows differ by a generated increment in one
    direction. This comparison uses induction and addition alone. -/
theorem rc_distance (w : rw_marked Q e o f M D P) (hx : rc_count Q e o x)
    (hy : rc_count Q e o y) :
    ∃ d, rc_count Q e o d ∧ (IntrinsicSum Q x d y ∨ IntrinsicSum Q y d x) := by
  have g := an_group w
  have lift {x y a b d} (s : IntrinsicSum Q x e a) (t : IntrinsicSum Q y e b)
      (h : IntrinsicSum Q x d y) : IntrinsicSum Q a d b :=
    an_swap w ((rc_add_step w s (an_swap w h)).mpr t)
  refine rc_induct hx (fun a => ∀ b, rc_count Q e o b →
    ∃ d, rc_count Q e o d ∧ (IntrinsicSum Q a d b ∨ IntrinsicSum Q b d a)) ?_ ?_ y hy
  · intro a ao b hb
    exact ⟨b,hb,.inl ((ag_rows w ao am_refl am_refl).mpr (g.reversible.zero g.origin b).1)⟩
  intro a b ha ih s u hu
  rcases rc_cases hu with uo|⟨v,hv,t⟩
  · exact ⟨b,rc_succ ha s,.inr ((ag_rows w uo am_refl am_refl).mpr
      (g.reversible.zero g.origin b).1)⟩
  obtain ⟨d,hd,p⟩ := ih v hv
  exact ⟨d,hd,p.imp (lift s t) (lift t s)⟩

/-- For a predicate that respects row agreement, the base case can
    be tested at the single chosen name of the origin. -/
theorem rc_induction (h : rc_count Q e o x) (S : X → Prop)
    (respect : ∀ a b, SameRow Q a b → S a → S b) (base : S o)
    (step : ∀ a b, rc_count Q e o a → S a → IntrinsicSum Q a e b → S b) : S x :=
  rc_induct h S (fun a ao => respect o a (am_rev ao) base) step

/-- The unit generates a domain of self-adjoint rows with induction,
    successor and both arithmetic operations. Excluding zero from the
    image of successor is a separate order argument. -/
theorem rc_from_rows (h : Concise.ContactInput.rows Q) :
    ∃ e o, Origin Q o ∧ ¬ SameRow Q e o ∧ rc_count Q e o o ∧ rc_count Q e o e ∧
      (∀ a b, rc_count Q e o a → SameRow Q a b → rc_count Q e o b) ∧
      (∀ a, rc_count Q e o a → am_star Q e o a a ∧
        (SameRow Q a o ∨ ∃ x, rc_count Q e o x ∧ IntrinsicSum Q x e a) ∧
        ∃ y, rc_count Q e o y ∧ IntrinsicSum Q a e y ∧
          ∀ b z, IntrinsicSum Q b e z → (SameRow Q a b ↔ SameRow Q y z)) ∧
      (∀ x y, rc_count Q e o x → rc_count Q e o y →
        (∃ z, rc_count Q e o z ∧ IntrinsicSum Q x y z ∧
          ∀ u, IntrinsicSum Q x y u → SameRow Q u z) ∧
        (∃ z, rc_count Q e o z ∧ am_mul Q e o x y z ∧
          ∀ u, am_mul Q e o x y u → SameRow Q u z) ∧
        (∃ d, rc_count Q e o d ∧ (IntrinsicSum Q x d y ∨ IntrinsicSum Q y d x))) ∧
      ∀ S : X → Prop, (∀ a, SameRow Q a o → S a) →
        (∀ a b, rc_count Q e o a → S a → IntrinsicSum Q a e b → S b) →
        ∀ x, rc_count Q e o x → S x := by
  obtain ⟨e,o,f,M,D,P,w⟩ := rw_literal.mp h
  refine ⟨e,o,ra_origin w,am_one_live w,rc_zero,rc_one w,fun _ _ => rc_move w,
    fun _ ha => ⟨rc_self w ha,rc_cases ha,rc_successor w ha⟩,?_,
    fun S zero step _ hx => rc_induct hx S zero step⟩
  intro x y hx hy
  obtain ⟨add,mul⟩ := rc_total w hx hy
  exact ⟨add,mul,rc_distance w hx hy⟩

#print axioms rc_count
#print axioms rc_null
#print axioms rc_zero
#print axioms rc_succ
#print axioms rc_induct
#print axioms rc_cases
#print axioms rc_move
#print axioms rc_one
#print axioms rc_self
#print axioms rc_axis
#print axioms rc_injective
#print axioms rc_successor
#print axioms rc_add_step
#print axioms rc_mul_step
#print axioms rc_add
#print axioms rc_mul
#print axioms rc_add_zero
#print axioms rc_mul_zero
#print axioms rc_total
#print axioms rc_distance
#print axioms rc_induction
#print axioms rc_from_rows
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
