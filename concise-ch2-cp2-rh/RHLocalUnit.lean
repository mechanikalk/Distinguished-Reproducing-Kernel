import RHLocalCompare
import RHLocalSeparation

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

/-- When the blank is re-evaluated, a contact agreeing transversely
    with the unit is an admissible output of the very same diagram. -/
theorem local_at_blank (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (xe : Q x e) (same : Contact.Agree Q f x e) : LocalAnchor Q e f d o x := by
  obtain ⟨oe,a,b,c,u,ea,oa,fb,ab,ce,bc,eu,uc,ee⟩ :=
    local_origin (d:=d) sym loop zero rot fe
  have read := (frame_directional sym).mpr (rb_shift_meet sym xe loop)
  exact ⟨fun t ft => (oe t ft).trans (same t ft).symm,a,b,c,u,ea,oa,fb,ab,ce,bc,eu,uc,
    fun t et => (read t et).trans (ee t et)⟩

/-- Every forward-compatible rule assigns a unique row at each
    input. For an actual test the direction is automatically live. -/
theorem local_deterministic (sym : ∀ x y, Q x y → Q y x)
    (m : ContactForward Q f M) (xu : M x u) (xv : M x v) : Contact.Row Q u v := by
  intro t
  have test (nt : ¬ Origin Q t) : Q u t ↔ Q v t :=
    m.2.1 nt xu xv (fun _ _ => Iff.rfl) t (.inl rfl)
  exact ⟨fun h => (test (fun z => z u (sym _ _ h))).mp h,
    fun h => (test (fun z => z v (sym _ _ h))).mpr h⟩

/-- The diagram itself gives the single contact restriction.
    No initial requirement on the dimension enters this implication. -/
theorem local_unit_output (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (m : ContactForward Q f (LocalAnchor Q e f d)) :
    ∀ x, Q x e → Contact.Agree Q f x e → Contact.Row Q x e := by
  intro x xe same
  exact local_deterministic sym m (local_at_blank sym loop zero rot fe xe same)
    (local_origin sym loop zero rot fe)

/-- The same unit and the same inputs, on every occurrence of the
    diagram. The common contact can vary freely between evaluations. -/
def LocalStep (Q : X → X → Prop) (e f x u : X) :=
  ∃ d, Q d e ∧ Q d f ∧ LocalAnchor Q e f d x u

theorem local_step_of_motion (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (m : ContactForward Q f M) (fy : M f y) (ye : Q y e) :
    ContactForward Q f (LocalStep Q e f) := by
  have run := ((raw_whole sym loop).mp whole).1
  have yf := (m.2.2 fy f (.inl rfl)).mp ((rot.1.edge fe fe).mpr loop)
  have eq (x z : X) : LocalStep Q e f x z ↔ LocalAnchor Q e f y x z := by
    refine ⟨?_,fun h => ⟨y,ye,yf,h⟩⟩
    rintro ⟨d,de,df,h⟩
    exact local_rename (local_corner sym both de df ye yf) h
  have test := local_forward_pair sym loop whole rot fe both m fy ye ye yf
  have p := local_glue sym loop rot fe run both ye yf test
  refine ⟨fun x => (p.1 x).imp (fun z h => (eq x z).mpr h),?_,?_⟩
  · intro k x a u v nk xu av
    exact p.2.1 nk ((eq x u).mp xu) ((eq a v).mp av)
  intro x u xu
  exact p.2.2 ((eq x u).mp xu)

/-- Every compatible step yields an ordinary forward change and
    the contact restriction simultaneously. No chosen d is retained. -/
theorem local_step_data (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (step : ContactForward Q f (LocalStep Q e f)) :
    (∀ x, Q x e → Contact.Agree Q f x e → Contact.Row Q x e) ∧
    (∃ y, LocalStep Q e f f y ∧ Q y e) := by
  have run := ((raw_whole sym loop).mp whole).1
  obtain ⟨o,zero⟩ := contact_empty sym loop rot fe run (raw_projection sym loop whole)
  obtain ⟨_,d,de,df,_⟩ := step.1 o
  refine ⟨?_,d,⟨d,de,df,local_hit sym loop zero rot fe de df⟩,de⟩
  intro x xe fx
  exact local_deterministic sym step
    (show LocalStep Q e f o x from ⟨d,de,df,local_at_blank sym loop zero rot fe xe fx⟩)
    (show LocalStep Q e f o e from ⟨d,de,df,local_origin sym loop zero rot fe⟩)

#print axioms local_at_blank
#print axioms local_deterministic
#print axioms local_unit_output
#print axioms LocalStep
#print axioms local_step_of_motion
#print axioms local_step_data
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
