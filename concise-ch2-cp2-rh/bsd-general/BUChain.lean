import BUInterval

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X}

/-- Start with no affine positions. Count an adjoining only when
    all its new positions satisfy the strict recovery test. -/
def BUChain (Q : X → X → Prop) (e o A B s : X) (C : X → Prop) : Prop :=
  ∀ R : X → (X → Prop) → Prop,
    (∀ i, SameRow Q i o → R i (fun _ => False)) →
    (∀ i j H x, R i H → IntrinsicSum Q i e j → BULive Q e o A B x →
      BUFree Q e o A B H x → R j (BUSpan Q e o A B H x)) → R s C

def BUIndependent (Q : X → X → Prop) (e o A B s : X) : Prop :=
  ∃ C, BUChain Q e o A B s C

/-- Use the interval test on the next enlargement. -/
def BUAdvance (Q : X → X → Prop) (e o A B s : X) : Prop :=
  ∃ C x, BUChain Q e o A B s C ∧ BULive Q e o A B x ∧
    BUInterval Q e o A B C (BUSpan Q e o A B C x)

theorem bu_begin (so : SameRow Q s o) :
    BUChain Q e o A B s (fun _ => False) := fun _ base _ => base s so

theorem bu_more (path : BUChain Q e o A B s C) (st : IntrinsicSum Q s e t)
    (pt : BULive Q e o A B x) (free : BUFree Q e o A B C x) :
    BUChain Q e o A B t (BUSpan Q e o A B C x) :=
  fun R base step => step s t C x (path R base step) st pt free

theorem bu_closed (w : rw_marked Q e o f M D P) (path : BUChain Q e o A B s C) :
    rc_count Q e o s ∧ BUClosed Q e o A B C := by
  refine path (fun i H => rc_count Q e o i ∧ BUClosed Q e o A B H) ?_ ?_
  · exact fun _ io => ⟨rc_null io,fun _ h => h.elim,fun _ _ h _ => h,fun _ _ _ h _ _ => h⟩
  exact fun _ _ _ _ old ij pt _ => ⟨rc_succ old.1 ij,bu_span w old.2 pt⟩

theorem bu_index (w : rw_marked Q e o f M D P) (path : BUChain Q e o A B s C)
    (st : SameRow Q s t) : BUChain Q e o A B t C := by
  refine path (fun i H => ∀ j, SameRow Q i j → BUChain Q e o A B j H)
    (fun _ io _ ij => bu_begin (am_trans (am_rev ij) io)) ?_ t st
  intro i j H x prev ij pt new k jk
  exact bu_more (prev i am_refl) ((ag_rows w am_refl am_refl jk).mp ij) pt new

theorem bu_advance (w : rw_marked Q e o f M D P)
    (hs : rc_count Q e o s) (st : IntrinsicSum Q s e t) :
    BUIndependent Q e o A B t ↔ BUAdvance Q e o A B s := by
  constructor
  · rintro ⟨C,path⟩
    refine (path (fun j H => BUChain Q e o A B j H ∧
      (IntrinsicSum Q s e j → BUAdvance Q e o A B s)) ?_ ?_).2 st
    · exact fun _ jo => ⟨bu_begin jo,fun sj => (roc_live w hs sj jo).elim⟩
    intro i j H x old ij pt new
    exact ⟨bu_more old.1 ij pt new,fun sj =>
      ⟨H,x,bu_index w old.1 (rc_injective w ij sj am_refl),pt,
        (bu_interval w (bu_closed w old.1).2 pt).mp new⟩⟩
  rintro ⟨C,x,path,pt,interval⟩
  exact ⟨_,bu_more path st pt ((bu_interval w (bu_closed w path).2 pt).mpr interval)⟩

/-- A strict drop replaces the last generator at fixed depth.
    Arbitrarily many such drops do not count as extra choices. -/
theorem bu_fixed (w : rw_marked Q e o f M D P)
    (path : BUChain Q e o A B s C) (st : IntrinsicSum Q s e t)
    (pt : BULive Q e o A B x) (free : BUFree Q e o A B C x)
    (hk : rc_count Q e o k) :
    ∃ y, BUDrops Q e o A B C x k y ∧ BUSpan Q e o A B C x y ∧
      BUChain Q e o A B t (BUSpan Q e o A B C y) := by
  obtain ⟨y,desc,xy,new⟩ := bu_drops free hk
  have live := (bu_span w (bu_closed w path).2 pt).1 y xy
  exact ⟨y,desc,xy,bu_more path st live new⟩

#print axioms BUChain
#print axioms BUIndependent
#print axioms BUAdvance
#print axioms bu_begin
#print axioms bu_more
#print axioms bu_closed
#print axioms bu_index
#print axioms bu_advance
#print axioms bu_fixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
