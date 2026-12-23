import ArrowGeometry

/-! Two directions distinguish all rows. Proofs from 9fc26aff1. -/

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

-- directional/RHDirectionalSelection.lean
section
variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w : X}
variable {K L : X → X → X → Prop}

/-- All three motion laws and the turn inverse precede selection. -/
theorem directional_motion (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ f, Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x y u v, LocalStep Q e f x u → LocalStep Q e f y v →
      (Contact.Agree Q k x y ↔ Contact.Agree Q k u v)) ∧
    hs_perp_motion Q (PathTurn Q f e) ∧ PathTurn Q f e f e ∧
    ∀ x y, PathTurn Q f e x y ↔
      ∃ z u, PathTurn Q f e y z ∧ PathTurn Q f e z u ∧ PathTurn Q f e u x := by
  have old := directional_forward given.2
  obtain ⟨mark,_⟩ := before_selection_point old
  refine ⟨mark.mp given.1,?_⟩
  intro e ee
  obtain ⟨_,f,ff,_,_,each,agree,rot,fe,inv⟩ := before_selection_at old ee
  exact ⟨f,ff,each,agree,rot,fe,inv⟩

end

-- overlap/RHOverlapSelection.lean
section
variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w : X}
variable {K L : X → X → X → Prop}

/-- All three motion laws and the turn inverse precede selection. -/
theorem overlap_motion (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → (Contact.A Q e x ∨ Q x x) →
      (∀ a, Contact.A Q e a → ¬ Q x a) ∨
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, Contact.A Q e a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ f, Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x y u v, LocalStep Q e f x u → LocalStep Q e f y v →
      (Contact.Agree Q k x y ↔ Contact.Agree Q k u v)) ∧
    hs_perp_motion Q (PathTurn Q f e) ∧ PathTurn Q f e f e ∧
    ∀ x y, PathTurn Q f e x y ↔
      ∃ z u, PathTurn Q f e y z ∧ PathTurn Q f e z u ∧ PathTurn Q f e u x := by
  exact directional_motion (overlap_forward given)

end

-- pencil/RHPencilSelection.lean
section
variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w : X}
variable {K L : X → X → X → Prop}

/-- All three motion laws and the turn inverse precede selection. -/
theorem pencil_motion (given : (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    ∃ i j, Q i j ∧ ∀ k x t, Q k k → (Contact.Row Q x i ∨ Contact.A Q k x) → Q x t →
        (∀ a, Contact.A Q k a → ¬ Q x a) ∨
        ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
          ∃ a, Contact.A Q k a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) k a) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ f, Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x y u v, LocalStep Q e f x u → LocalStep Q e f y v →
      (Contact.Agree Q k x y ↔ Contact.Agree Q k u v)) ∧
    hs_perp_motion Q (PathTurn Q f e) ∧ PathTurn Q f e f e ∧
    ∀ x y, PathTurn Q f e x y ↔
      ∃ z u, PathTurn Q f e y z ∧ PathTurn Q f e z u ∧ PathTurn Q f e u x := by
  exact overlap_motion (pencil_forward given)

end

-- polarization/RHPolarSelection.lean
section
variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w g h m n l : X}

/-- Return on axis squares supplies all three motion results. -/
theorem polar_local_motion (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ f, Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x y u v, LocalStep Q e f x u → LocalStep Q e f y v →
      (Contact.Agree Q k x y ↔ Contact.Agree Q k u v)) ∧
    hs_perp_motion Q (PathTurn Q f e) ∧ PathTurn Q f e f e ∧
    ∀ x y, PathTurn Q f e x y ↔
      ∃ z u, PathTurn Q f e y z ∧ PathTurn Q f e z u ∧ PathTurn Q f e u x := by
  obtain ⟨entries,rows⟩ := polar_local given
  exact pencil_motion (polar_forward entries rows)

end

-- observability/SightViews.lean
section
variable {X : Type} {Q : X → X → Prop}

/-- Compare the full contact relation with one direction at a time.
    The same transverse unit witnesses the missed contact, supplies
    the second direction and participates in the local step. -/
def ViewLaws (Q : X → X → Prop) : Prop :=
  (∃ e, Q e e) ∧
  (∀ R, SameViews Q R → ∃ S, SameViews Q S ∧
    (∀ x y, ReadThrough Q R S x y ↔ Q x y) ∧
    (∀ x y, ReadThrough Q S R x y ↔ Q x y)) ∧
  (∀ x y, Contact.Row Q x y ↔ ∀ k, Contact.Agree Q k x y) ∧
  (∀ x y u v, ActiveLink Q x y u v → (Contact.Row Q x y ↔ Contact.Row Q u v)) ∧
  (∀ e, Q e e → ∃ f o, Q f f ∧ Origin Q o ∧ ¬ Q o f ∧
    Contact.Agree Q e f o ∧ (∀ R, SameViews Q R → (R e f ↔ R e o)) ∧
    (∀ x y, Contact.Row Q x y ↔ Contact.Agree Q e x y ∧ Contact.Agree Q f x y) ∧
    (∀ x, ∃ u, LocalStep Q e f x u) ∧
    ∀ x y u v, LocalStep Q e f x u → LocalStep Q e f y v →
      (Contact.Row Q x y ↔ Contact.Row Q u v)) ∧
  ∀ (Y : Type) (R : Y → Y → Prop) (F : X → Y → Prop),
    (∀ x, ∃ u, F x u) →
    (∀ x y u v, F x u → F y v → (Q x y ↔ R u v)) →
    ∀ x y u v, F x u → F y v → Contact.Row R u v → Contact.Row Q x y

/-- At any unit a live transverse row agrees with a blank on this
    direction, even as the comparison table varies. The two directions
    together recover every row distinction. A total correspondence
    carrying contacts both ways needs no surjectivity to reflect rows. -/
theorem sight_views (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    ViewLaws Q := by
  have bare := given.2.1
  have sym := bare_symmetric bare
  have ret := (polar_local given).1.2.2
  have live := overlap_uniform_of_entry sym ret
  refine ⟨(polar_select given).1,fun _ r => views_inverse sym r,Contact.whole Q,
    fun _ _ _ _ link => projection_diagonal bare link,?_,?_⟩
  · intro e ee
    obtain ⟨f,ff,total,keep,rot,fe,_⟩ := (polar_local_motion given).2 e ee
    obtain ⟨o,_,_,zero,_⟩ := (bare e e e).mp ee
    have off : ∀ t, Contact.A Q e t → ¬ Q f t :=
      fun _ et => hs_perp_line rot fe (frame_direction.mp et)
    have quiet : Contact.Agree Q e f o := fun t et =>
      ⟨fun h => (off t et h).elim,fun h => (zero t h).elim⟩
    have diff : ¬ Contact.A Q e f := fun ef => off f ef ff
    refine ⟨f,o,ff,zero,zero f,quiet,(polar_read bare ret ee f o).mpr quiet,?_,?_,?_⟩
    · intro x y
      exact ⟨fun r => ⟨(Contact.whole Q x y).mp r e,(Contact.whole Q x y).mp r f⟩,
        fun h => affine_separate bare live ee ff diff h.1 h.2⟩
    · intro x
      obtain ⟨u,_,step,_⟩ := total x
      exact ⟨u,step⟩
    intro x y u v xu yv
    exact ⟨fun r => (Contact.whole Q u v).mpr fun k =>
        (keep k x y u v xu yv).mp ((Contact.whole Q x y).mp r k),
      fun r => (Contact.whole Q x y).mpr fun k =>
        (keep k x y u v xu yv).mpr ((Contact.whole Q u v).mp r k)⟩
  intro Y R F total edge x y u v xu yv same t
  obtain ⟨w,tw⟩ := total t
  exact (edge x t u w xu tw).trans ((same w).trans (edge y t v w yv tw).symm)

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
