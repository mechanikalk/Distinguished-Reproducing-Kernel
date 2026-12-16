import ReturnOrderCounting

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
variable {e f o a b c d h i j k l x y z w u v t : X}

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

/-! External comparison only. The intrinsic count domain, its recursion
    equations and the exclusion of zero successors precede this module.
    A numerical label designates a row, without choosing a name for it. -/

def rnum_at (Q : X → X → Prop) (e o : X) (n : Nat) : X → Prop :=
  Nat.rec (motive := fun _ => X → Prop) (fun x => SameRow Q x o)
    (fun _ prev x => ∃ a, prev a ∧ IntrinsicSum Q a e x) n

variable {m n : Nat}

theorem rnum_zero : rnum_at Q e o 0 o := am_refl

theorem rnum_step (h : rnum_at Q e o n x) (s : IntrinsicSum Q x e y) :
    rnum_at Q e o (Nat.succ n) y := ⟨x,h,s⟩

theorem rnum_one (w : rw_marked Q e o f M D P) : rnum_at Q e o 1 e :=
  rnum_step rnum_zero ((an_group w).reversible.zero (ra_origin w) e).1

theorem rnum_count (h : rnum_at Q e o n x) : rc_count Q e o x := by
  refine Nat.rec (motive := fun k => ∀ a, rnum_at Q e o k a → rc_count Q e o a)
    (fun _ r => rc_null r) ?_ n x h
  rintro k ih a ⟨b,r,s⟩
  exact rc_succ (ih b r) s

theorem rnum_cover (h : rc_count Q e o x) : ∃ n, rnum_at Q e o n x := by
  refine h (fun a => ∃ k, rnum_at Q e o k a) (fun _ r => ⟨0,r⟩) ?_
  rintro a b ⟨k,p⟩ s
  exact ⟨Nat.succ k,rnum_step p s⟩

theorem rnum_total (w : rw_marked Q e o f M D P) (n : Nat) :
    ∃ x, rnum_at Q e o n x := by
  refine Nat.rec (motive := fun k => ∃ x, rnum_at Q e o k x) ⟨o,rnum_zero⟩ ?_ n
  rintro k ⟨x,h⟩
  obtain ⟨y,s⟩ := (an_group w).reversible.total x e
  exact ⟨y,rnum_step h s⟩

theorem rnum_move (w : rw_marked Q e o f M D P) (h : rnum_at Q e o n x)
    (r : SameRow Q x y) : rnum_at Q e o n y := by
  cases n with
  | zero => exact am_trans (am_rev r) h
  | succ k =>
    obtain ⟨a,p,s⟩ := h
    exact rnum_step p ((ag_rows w am_refl am_refl r).mp s)

theorem rnum_unique (w : rw_marked Q e o f M D P)
    (h : rnum_at Q e o n x) (j : rnum_at Q e o n y) : SameRow Q x y := by
  refine Nat.rec (motive := fun k => ∀ a b, rnum_at Q e o k a →
    rnum_at Q e o k b → SameRow Q a b)
    (fun _ _ r s => am_trans r (am_rev s)) ?_ n x y h j
  rintro k ih a b ⟨u,p,s⟩ ⟨v,q,t⟩
  exact (an_group w).single ((ag_rows w (ih u v p q) am_refl am_refl).mp s) t

theorem rnum_live (w : rw_marked Q e o f M D P)
    (h : rnum_at Q e o (Nat.succ n) x) : ¬ SameRow Q x o := by
  obtain ⟨a,p,s⟩ := h
  exact roc_live w (rnum_count p) s

/-- The labels do not cycle. Cancel simultaneous successor steps.
    A remaining successor cannot represent the zero row. -/
theorem rnum_faithful (w : rw_marked Q e o f M D P)
    (h : rnum_at Q e o m x) (j : rnum_at Q e o n y) (r : SameRow Q x y) : m = n := by
  refine Nat.rec (motive := fun i => ∀ k a b, rnum_at Q e o i a →
    rnum_at Q e o k b → SameRow Q a b → i = k) ?_ ?_ m n x y h j r
  · intro k a b p q row
    cases k with
    | zero => rfl
    | succ k => exact (rnum_live w q (am_trans (am_rev row) p)).elim
  intro i ih k a b p q row
  cases k with
  | zero => exact (rnum_live w p (am_trans row q)).elim
  | succ k =>
    obtain ⟨u,pu,s⟩ := p
    obtain ⟨v,qv,t⟩ := q
    exact congrArg Nat.succ (ih k u v pu qv (rc_injective w s t row))

theorem rnum_same (w : rw_marked Q e o f M D P)
    (h : rnum_at Q e o m x) (j : rnum_at Q e o n y) : SameRow Q x y ↔ m = n := by
  refine ⟨rnum_faithful w h j,?_⟩
  intro p
  cases p
  exact rnum_unique w h j

/-- The recurrences in the generated domain agree with the defining
    recursion of the external operations in the second argument. -/
theorem rnum_add (w : rw_marked Q e o f M D P)
    (h : rnum_at Q e o m x) (j : rnum_at Q e o n y) (s : IntrinsicSum Q x y z) :
    rnum_at Q e o (m + n) z := by
  refine Nat.rec (motive := fun k => ∀ b c, rnum_at Q e o k b →
    IntrinsicSum Q x b c → rnum_at Q e o (m + k) c) ?_ ?_ n y z j s
  · exact fun _ _ p t => rnum_move w h ((rc_add_zero w p).mp t)
  rintro k ih b c ⟨a,p,t⟩ r
  obtain ⟨d,u⟩ := (an_group w).reversible.total x a
  exact rnum_step (ih a d p u) ((rc_add_step w t u).mp r)

theorem rnum_mul (w : rw_marked Q e o f M D P)
    (h : rnum_at Q e o m x) (j : rnum_at Q e o n y) (s : am_mul Q e o x y z) :
    rnum_at Q e o (m * n) z := by
  have rx := rc_axis w (rnum_count h)
  refine Nat.rec (motive := fun k => ∀ b c, rnum_at Q e o k b →
    am_mul Q e o x b c → rnum_at Q e o (m * k) c) ?_ ?_ n y z j s
  · exact fun _ _ p t => (rc_mul_zero w rx p).mp t
  rintro k ih b c ⟨a,p,t⟩ r
  obtain ⟨d,u,_⟩ := am_total w rx a
  exact rnum_add w (ih a d p u) h ((rc_mul_step w t u).mp r)

theorem rnum_add_iff (w : rw_marked Q e o f M D P)
    (h : rnum_at Q e o m x) (j : rnum_at Q e o n y) :
    IntrinsicSum Q x y z ↔ rnum_at Q e o (m + n) z := by
  refine ⟨rnum_add w h j,?_⟩
  intro p
  obtain ⟨a,s⟩ := (an_group w).reversible.total x y
  exact (ag_rows w am_refl am_refl (rnum_unique w (rnum_add w h j s) p)).mp s

theorem rnum_mul_iff (w : rw_marked Q e o f M D P)
    (h : rnum_at Q e o m x) (j : rnum_at Q e o n y) :
    am_mul Q e o x y z ↔ rnum_at Q e o (m * n) z := by
  refine ⟨rnum_mul w h j,?_⟩
  intro p
  obtain ⟨a,s,_⟩ := am_total w (rc_axis w (rnum_count h)) y
  exact am_move w s am_refl am_refl (rnum_unique w (rnum_mul w h j s) p)

/-- This external order calculation uses the constructors of Nat.le. -/
theorem rnum_gap : m < n ↔ ∃ k, m + Nat.succ k = n := by
  constructor
  · intro h
    change Nat.le (Nat.succ m) n at h
    induction h with
    | refl => exact ⟨0,rfl⟩
    | step _ ih =>
      obtain ⟨k,p⟩ := ih
      exact ⟨Nat.succ k,congrArg Nat.succ p⟩
  rintro ⟨k,p⟩
  cases p
  exact Nat.rec (motive := fun i => Nat.le (Nat.succ m) (m + Nat.succ i))
    Nat.le.refl (fun _ hi => Nat.le.step hi) k

theorem rnum_less (w : rw_marked Q e o f M D P)
    (h : rnum_at Q e o m x) (j : rnum_at Q e o n y) :
    ro_less Q e o x y ↔ m < n := by
  apply (roc_gap w (rnum_count h) (rnum_count j)).trans
  apply Iff.trans _ rnum_gap.symm
  constructor
  · rintro ⟨d,hd,nd,s⟩
    obtain ⟨k,p⟩ := rnum_cover hd
    cases k with
    | zero => exact (nd p).elim
    | succ k => exact ⟨k,rnum_faithful w (rnum_add w h p s) j am_refl⟩
  rintro ⟨k,p⟩
  obtain ⟨d,r⟩ := rnum_total w (Nat.succ k)
  exact ⟨d,rnum_count r,rnum_live w r,(rnum_add_iff w h r).mpr (p.symm ▸ j)⟩

theorem rnum_characteristic (w : rw_marked Q e o f M D P)
    (h : rnum_at Q e o n x) : SameRow Q x o ↔ n = 0 := rnum_same w h rnum_zero

/-- A positive integer scalar annihilates only the zero row. -/
theorem rnum_regular (w : rw_marked Q e o f M D P)
    (h : rnum_at Q e o (Nat.succ n) x) (p : am_mul Q e o x y z) :
    SameRow Q z o ↔ SameRow Q y o :=
  ⟨fun r => ((am_zero w p).mp r).resolve_left (rnum_live w h),
    fun r => (am_zero w p).mpr (.inr r)⟩

theorem rnum_generated (w : rw_marked Q e o f M D P) (x : X) :
    rc_count Q e o x ↔ ∃ n, rnum_at Q e o n x ∧ ∀ m, rnum_at Q e o m x → m = n := by
  constructor
  · intro hx
    obtain ⟨n,p⟩ := rnum_cover hx
    exact ⟨n,p,fun _ q => rnum_faithful w q p am_refl⟩
  rintro ⟨_,p,_⟩
  exact rnum_count p

theorem rnum_represent (w : rw_marked Q e o f M D P) (n : Nat) :
    ∃ x, rnum_at Q e o n x ∧ ∀ y, rnum_at Q e o n y ↔ SameRow Q y x := by
  obtain ⟨x,p⟩ := rnum_total w n
  exact ⟨x,p,fun _ => ⟨fun q => rnum_unique w q p,fun r => rnum_move w p (am_rev r)⟩⟩

/-- The generated rows, with their own arithmetic and strict order,
    correspond exactly to the natural numbers. The correspondence is
    relational so that it need not select representatives. -/
theorem rnum_from_rows (h : Concise.ContactInput.rows Q) :
    ∃ e o, Origin Q o ∧ ¬ SameRow Q e o ∧
      rnum_at Q e o 0 o ∧ rnum_at Q e o 1 e ∧
      (∀ n, ∃ x, rnum_at Q e o n x ∧ ∀ y, rnum_at Q e o n y ↔ SameRow Q y x) ∧
      (∀ x, rc_count Q e o x ↔ ∃ n, rnum_at Q e o n x ∧ ∀ m, rnum_at Q e o m x → m = n) ∧
      (∀ n x, rnum_at Q e o n x → (SameRow Q x o ↔ n = 0)) ∧
      (∀ n x y z, rnum_at Q e o (Nat.succ n) x → am_mul Q e o x y z →
        (SameRow Q z o ↔ SameRow Q y o)) ∧
      ∀ m n x y, rnum_at Q e o m x → rnum_at Q e o n y →
        (SameRow Q x y ↔ m = n) ∧ (ro_less Q e o x y ↔ m < n) ∧
        (∀ z, IntrinsicSum Q x y z ↔ rnum_at Q e o (m + n) z) ∧
        (∀ z, am_mul Q e o x y z ↔ rnum_at Q e o (m * n) z) := by
  obtain ⟨e,o,f,M,D,P,w⟩ := rw_literal.mp h
  exact ⟨e,o,ra_origin w,am_one_live w,rnum_zero,rnum_one w,rnum_represent w,
    rnum_generated w,fun _ _ => rnum_characteristic w,fun _ _ _ _ => rnum_regular w,
    fun _ _ _ _ p q => ⟨rnum_same w p q,rnum_less w p q,fun _ => rnum_add_iff w p q,
      fun _ => rnum_mul_iff w p q⟩⟩

#print axioms rnum_at
#print axioms rnum_zero
#print axioms rnum_step
#print axioms rnum_one
#print axioms rnum_count
#print axioms rnum_cover
#print axioms rnum_total
#print axioms rnum_move
#print axioms rnum_unique
#print axioms rnum_live
#print axioms rnum_faithful
#print axioms rnum_same
#print axioms rnum_add
#print axioms rnum_mul
#print axioms rnum_add_iff
#print axioms rnum_mul_iff
#print axioms rnum_gap
#print axioms rnum_less
#print axioms rnum_characteristic
#print axioms rnum_regular
#print axioms rnum_generated
#print axioms rnum_represent
#print axioms rnum_from_rows
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
