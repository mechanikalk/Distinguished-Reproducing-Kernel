import RHSpinJoint
import RHSpinIdentify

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

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}


/-- Each original motion supplies the pointwise test, for the same marks. -/
theorem spin_trials (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) :
    ∀ x, ∃ u, TurnAt Q f e x u := by
  intro x
  obtain ⟨u,xu⟩ := rot.1.left x
  exact ⟨u,(spin_graph sym loop run rot fe eq x u).mpr ⟨u,xu,fun _ => Iff.rfl⟩⟩

/-- At fixed marks one can replace the global motion by a pointwise test. -/
theorem spin_iff (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (ff : Q f f) (fe : sx_quiet Q f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) :
    (∃ R, hs_perp_motion Q R ∧ R f e) ↔
    ∀ x, ∃ u, TurnAt Q f e x u :=
  ⟨fun ⟨_,rot,across⟩ => spin_trials sym loop run rot across eq,
    spin_construct sym loop run ff fe eq⟩

/-- The first test itself gives the entire relation, including all
    representatives of each output row. -/
theorem spin_canonical (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (ff : Q f f) (fe : sx_quiet Q f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (one : ∀ x, ∃ u, TurnAt Q f e x u) :
    hs_perp_motion Q (TurnAt Q f e) ∧ TurnAt Q f e f e := by
  have total := spin_joint sym loop run ff fe eq one
  obtain ⟨rot,across⟩ := spin_motion sym loop run ff fe eq total
  refine ⟨⟨⟨one,?_,?_⟩,?_⟩,across.1⟩
  · intro u
    obtain ⟨x,xu⟩ := rot.1.right u
    exact ⟨x,xu.1⟩
  · intro x y u v xu yv
    exact rot.1.edge ⟨xu,fun _ ej => spin_extend sym loop run ff fe eq one xu ej⟩
      ⟨yv,fun _ ej => spin_extend sym loop run ff fe eq one yv ej⟩
  intro x u xu y yx yu
  exact (spin_quiet sym).mp xu.1 y (frame_direction.mpr (total_aligned_flip yx)) (sym _ _ yu)

/-- Any two perpendicular motions with these marks agree on every output row. -/
theorem spin_only (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (other : hs_perp_motion Q S) (across : S f e) (xu : R x u) (xv : S x v) :
    Contact.Row Q u v := by
  have test := (spin_graph sym loop run other across eq x v).mpr ⟨v,xv,fun _ => Iff.rfl⟩
  obtain ⟨a,xa,av⟩ := (spin_graph sym loop run rot fe eq x v).mp test
  intro t
  obtain ⟨w,wt⟩ := rot.1.right t
  exact (rot.1.edge xu wt).symm.trans ((rot.1.edge xa wt).trans (av t))

/-- Every chain of four answers returns the entire row. -/
theorem spin_period (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (ff : Q f f) (fe : sx_quiet Q f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (one : ∀ x, ∃ u, TurnAt Q f e x u)
    (xy : TurnAt Q f e x y) (yz : TurnAt Q f e y z)
    (zu : TurnAt Q f e z u) (uv : TurnAt Q f e u v) : Contact.Row Q x v := by
  obtain ⟨rot,h⟩ := spin_canonical sym loop run ff fe eq one
  obtain ⟨o,zero,oe⟩ := lift_blank sym loop run rot h eq
  have cover := lift_cover sym loop run rot h eq
  have slide := local_slide sym loop zero rot h (lift_whole sym loop run rot h eq)
    cover (lift_step sym eq) oe
  exact early_four_turns sym loop zero rot h slide ⟨e,oe,am_refl⟩ run cover
    (lift_two_axes eq) xy yz zu uv

/-- Reversing one step is exactly taking three forward steps.
    The endpoints have their original names. -/
theorem spin_inverse (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (ff : Q f f) (fe : sx_quiet Q f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (one : ∀ x, ∃ u, TurnAt Q f e x u) :
    TurnAt Q f e x y ↔
    ∃ z u, TurnAt Q f e y z ∧ TurnAt Q f e z u ∧ TurnAt Q f e u x := by
  constructor
  · intro xy
    obtain ⟨z,yz⟩ := one y
    obtain ⟨u,zu⟩ := one z
    obtain ⟨v,uv⟩ := one u
    have row := spin_period sym loop run ff fe eq one xy yz zu uv
    exact ⟨z,u,yz,zu,spin_rename uv (fun t => (row t).symm)⟩
  rintro ⟨z,u,yz,zu,ux⟩
  obtain ⟨v,xv⟩ := one x
  have row := spin_period sym loop run ff fe eq one yz zu ux xv
  exact spin_rename xv (fun t => (row t).symm)

/-- All names of the returned row are allowed, including x itself. -/
theorem spin_every (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (ff : Q f f) (fe : sx_quiet Q f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (one : ∀ x, ∃ u, TurnAt Q f e x u) :
    ∀ x, ∃ y z u, TurnAt Q f e x y ∧ TurnAt Q f e y z ∧
      TurnAt Q f e z u ∧ TurnAt Q f e u x := by
  intro x
  obtain ⟨y,xy⟩ := one x
  obtain ⟨z,u,yz,zu,ux⟩ := (spin_inverse sym loop run ff fe eq one).mp xy
  exact ⟨y,z,u,xy,yz,zu,ux⟩

/-- The local tests imply reversed comparison for every pair of inputs. -/
theorem spin_law (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (ff : Q f f) (fe : sx_quiet Q f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (one : ∀ x, ∃ u, TurnAt Q f e x u) :
    ∀ x y u v, TurnAt Q f e x u → TurnAt Q f e y v → Contact.Match Q u v y x := by
  obtain ⟨rot,h⟩ := spin_canonical sym loop run ff fe eq one
  obtain ⟨o,zero,oe⟩ := lift_blank sym loop run rot h eq
  have cover := lift_cover sym loop run rot h eq
  have slide := local_slide sym loop zero rot h (lift_whole sym loop run rot h eq)
    cover (lift_step sym eq) oe
  intro x y u v xu yv
  exact spin_conjugate sym loop zero rot h run slide ⟨e,oe,am_refl⟩ xu yv

#print axioms spin_trials
#print axioms spin_iff
#print axioms spin_canonical
#print axioms spin_only
#print axioms spin_period
#print axioms spin_inverse
#print axioms spin_every
#print axioms spin_law
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
