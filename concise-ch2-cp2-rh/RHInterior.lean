import RHColumns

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

variable {S : X → Prop} {K L : X → X → X → Prop} {g h : X}

/-- The complementary column becomes the unit packet after the first
    reading. The initial norm has no effect on this column. -/
theorem second_start (w : rw_marked Q e o f M D P) (rz : Aligned Q e z)
    (rn : Aligned Q e n) : NormStep Q e o z n o e e e := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w) e
  exact ⟨o,o,am_zero_right w rz,zero.2,am_zero_right w rn,zero.1⟩

theorem last_diagonal (w : rw_marked Q e o f M D P)
    (step : NormStep Q e o z n v g y k) :
    Diagonal Q x y k t ↔ ∃ d, am_mul Q e o n v d ∧ IntrinsicSum Q t d x := by
  obtain ⟨_,a,_,_,nv,ak⟩ := step
  constructor
  · rintro ⟨d,dk,td⟩
    exact ⟨d,am_move w nv am_refl am_refl
      ((an_group w).cancel (an_swap w ak) (an_swap w dk) am_refl),td⟩
  rintro ⟨d,nd,td⟩
  exact ⟨d,(ag_rows w (am_congr w nv nd am_refl am_refl) am_refl am_refl).mp ak,td⟩

/-- Start the second continuant one reading later, then use identical
    edges for both. Before a last step, v is the interior continuant. -/
def AfterFirst (Q : X → X → Prop) (e o : X) (S : X → Prop)
    (K L : X → X → X → Prop) (z b u h v g : X) : Prop :=
  ∀ C : X → X → X → X → X → Prop,
    (∀ a n x j, ReadingEdge Q e o S K L e a n → NormStep Q e o z n e e x j → C a x j e e) →
    (∀ a u h v g b n x j y k, C a u h v g → ReadingEdge Q e o S K L a b n →
      NormStep Q e o z n u h x j → NormStep Q e o z n v g y k → C b x j y k) →
    C b u h v g

theorem strip_first (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (path : Columns Q e o S K L z b u h v g) :
    (b=e ∧ u=e ∧ h=e ∧ v=o ∧ g=e) ∨ AfterFirst Q e o S K L z b u h v g := by
  refine path (fun b u h v g => (b=e ∧ u=e ∧ h=e ∧ v=o ∧ g=e) ∨
    AfterFirst Q e o S K L z b u h v g) (.inl ⟨rfl,rfl,rfl,rfl,rfl⟩) ?_
  intro a u h v g b n x j y k prev edge one two
  apply Or.inr
  rcases prev with ⟨ha,hu,hh,hv,hg⟩|p
  · subst a u h v g
    obtain ⟨_,_,zo,hk,no,ny⟩ := two
    have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w) e
    have ke : k = e := pin (rw_exact pin am_unit)
      ((an_group w).single
        ((ag_rows w am_refl (am_congr w zo (am_zero_right w (ad_axis w zo)) am_refl am_refl)
          am_refl).mp hk) zero.2)
    subst k
    have ye : y = e := pin (rw_exact pin am_unit)
      ((an_group w).single
        ((ag_rows w (am_congr w no (am_zero_right w (ad_axis w no)) am_refl am_refl)
          am_refl am_refl).mp ny) zero.1)
    subst y
    exact fun _ start _ => start _ _ _ _ edge one
  exact fun C start step => step _ _ _ _ _ _ _ _ _ _ _ (p C start step) edge one two

theorem after_columns (w : rw_marked Q e o f M D P)
    (path : AfterFirst Q e o S K L z b u h v g) : Columns Q e o S K L z b u h v g := by
  refine path (Columns Q e o S K L z) ?_ (fun _ _ _ _ _ _ _ _ _ _ _ => columns_step)
  intro a n x j edge step
  obtain ⟨_,_,zu,_,nu,_⟩ := id step
  exact columns_step (fun _ start _ => start) edge step (second_start w (ad_axis w zu) (ad_axis w nu))

theorem interior_trace (w : rw_marked Q e o f M D P)
    (path : AfterFirst Q e o S K L z a u h v g)
    (edge : ReadingEdge Q e o S K L a b n)
    (one : NormStep Q e o z n u h x j) (two : NormStep Q e o z n v g y k) :
    Columns Q e o S K L z b x j y k ∧
    ∀ t, Diagonal Q x y k t ↔ ∃ d, am_mul Q e o n v d ∧ IntrinsicSum Q t d x :=
  ⟨columns_step (after_columns w path) edge one two,fun _ => last_diagonal w two⟩

#print axioms second_start
#print axioms last_diagonal
#print axioms strip_first
#print axioms after_columns
#print axioms interior_trace
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
