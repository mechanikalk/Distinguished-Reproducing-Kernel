import SignedReciprocal

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}

variable {H J R N : X → X → Prop}
variable {Z : X → X → X → X → Prop}


/-- A relation on a single table. Use any constant row to name zero
    and one. Read a nonzero interior point against itself. If its
    output stays inside, invert the entire table, extending by zero. -/
def hs_resolve (K : X → X → X → Prop) (x y z : X) :=
  ∃ i j a b, ConstantRow K j i ∧ rball (Links K) i j a ∧
    ¬ SameRow (Links K) a j ∧ K a a b ∧
    ((¬ rball (Links K) i j b ∧ K x y z) ∨
      (rball (Links K) i j b ∧ ∃ t, K x y t ∧ ac_recip (Links K) i j t z))

theorem hs_resolve_kept (w : rw_marked (Links K) e o f M D P)
    (c : hs_channel (Links K) e o (rmv (Links K) e o) K) :
    hs_resolve K x y z ↔ K x y z := by
  constructor
  · rintro ⟨i,j,a,b,m,h,n,v,q⟩
    obtain ⟨jo,ei⟩ := (hs_standard_marks w c).mp m
    have out := (hs_diagonal_names w c ei (am_rev jo) h n v).1
    exact (q.resolve_right (fun t => out t.1)).2
  intro hit
  obtain ⟨a,h,n⟩ := rball_nonzero w
  obtain ⟨b,v⟩ := hs_either_total w (rpb_realizes w).1 (hs_forget_direction c) a a
  exact ⟨e,o,a,b,(hs_standard_marks w c).mpr ⟨am_refl,am_refl⟩,h,n,v,
    .inl ⟨(hs_diagonal_names w c am_refl am_refl h n v).1,hit⟩⟩

theorem hs_resolve_inverted (w : rw_marked (Links K) e o f M D P)
    (c : hs_channel (Links K) e o (rmv (Links K) e o) L)
    (r : ∀ x y z, K x y z ↔ ∃ t, L x y t ∧ ac_recip (Links K) e o t z) :
    hs_resolve K x y z ↔ L x y z := by
  constructor
  · rintro ⟨i,j,a,b,m,h,n,v,q⟩
    obtain ⟨jo,ei⟩ := (hs_reciprocal_marks w c r).mp m
    obtain ⟨u,l,ub⟩ := (r a a b).mp v
    have inside := (hs_diagonal_names w c ei (am_rev jo) h n l).2 b ub
    obtain ⟨_,t,k,inv⟩ := q.resolve_left (fun s => s.1 inside)
    exact (hs_reciprocal_back w c r).mpr ⟨t,k,hs_rebase_recip w (am_rev ei) jo inv⟩
  intro hit
  obtain ⟨a,h,n⟩ := rball_nonzero w
  obtain ⟨u,l⟩ := hs_either_total w (rpb_realizes w).1 (hs_forget_direction c) a a
  obtain ⟨b,ub⟩ := ac_recip_total w (hs_standard_output w c l).1
  have inside := (hs_diagonal_names w c am_refl am_refl h n l).2 b ub
  exact ⟨e,o,a,b,(hs_reciprocal_marks w c r).mpr ⟨am_refl,am_refl⟩,h,n,
    (r a a b).mpr ⟨u,l,ub⟩,.inr ⟨inside,(hs_reciprocal_back w c r).mp hit⟩⟩

theorem hs_channel_transfer {Y : X → X → X → X → Prop}
    (c : hs_channel Q e o Y L) (k : ∀ x y z, K x y z ↔ L x y z) :
    hs_channel Q e o Y K := by
  rcases c with ⟨off,l⟩|⟨on,l⟩
  · exact .inl ⟨off,fun x y z => (k x y z).trans (l x y z)⟩
  exact .inr ⟨on,fun x y z => (k x y z).trans (l x y z)⟩

/-- The recovered table has an admitted response in the original
    presentation even when the supplied response fails admission. -/
theorem hs_resolve_read (w : rw_marked (Links K) e o f M D P)
    (p : rpb_test (Links K) o Z) (h : hs_either (Links K) e o Z K) :
    hs_channel (Links K) e o (rmv (Links K) e o) (hs_resolve K) := by
  rcases hs_either_cases w p h (fun _ _ => Iff.rfl) with ⟨c,a⟩|⟨_,L,g,r⟩
  · have g := (hs_standard_direction w).mpr (hs_admitted_cells w p c a)
    exact hs_channel_transfer g (fun _ _ _ => hs_resolve_kept w g)
  exact hs_channel_transfer g (fun _ _ _ => hs_resolve_inverted w g r)

#print axioms hs_resolve
#print axioms hs_resolve_kept
#print axioms hs_resolve_inverted
#print axioms hs_channel_transfer
#print axioms hs_resolve_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
