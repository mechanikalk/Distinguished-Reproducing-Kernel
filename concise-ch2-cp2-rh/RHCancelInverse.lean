import RHCancelRank

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}


theorem cancel_axis (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e)
    (total : ∀ x, ∃ u, LocalStep Q e f x u)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y) (fe : sx_quiet Q f e) :
    sx_quiet Q f x ↔ Contact.A Q e x := by
  have all (a : X) (ea : Contact.A Q e a) : sx_quiet Q f a := by
    rcases contact_reach sym loop run (frame_direction.mp ea) with z|⟨_,_,p,h⟩
    · exact fun t _ => z t
    exact oc_quiet sym p h fe
  refine ⟨?_,all x⟩
  intro miss
  obtain ⟨a,ea,xa⟩ := step_project total x
  have same : Same Q f a x := fun t ft =>
    ⟨fun h => (all a ea t ft h).elim,fun h => (miss t ft h).elim⟩
  have row := both a x (fun t et => (xa t et).symm) ((frame_directional sym).mpr same)
  exact frame_direction.mpr (am_along (frame_direction.mp ea) row)

/-- Conjugate the unit step to send e to the blank. The returning
    change has exactly the same one-sided comparison property. -/
theorem cancel_reverse (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (m : StepForward Q e f (LocalStep Q e f)) (fe : sx_quiet Q f e)
    (en : Contact.A Q e n) (no : LocalStep Q e f n o) :
    ∃ N, StepForward Q e f N ∧ N e o := by
  have oe := step_unit loop zero sym m.1 fe
  rcases contact_reach sym loop run (frame_direction.mp en) with z|⟨_,_,p,h⟩
  · have ne := m.2.1 loop (fun t _ => zero t) no oe
      (fun i _ => ⟨fun q => (z i q).elim,fun q => (zero i q).elim⟩)
    exact (zero e ((ne e (.inl rfl)).mpr loop)).elim
  obtain ⟨_,q,ne,oo⟩ := lift_keep_blank zero (rb_shift_back p) h
  exact ⟨_,step_conjugate sym m q,n,o,ne,no,oo⟩

theorem cancel_then (m : StepForward Q e f M) (n : StepForward Q e f N) :
    StepForward Q e f (fun x z => ∃ y, M x y ∧ N y z) := by
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨y,h⟩ := m.1 x
    obtain ⟨z,g⟩ := n.1 y
    exact ⟨z,y,h,g⟩
  · rintro k x a u v ke fa ⟨y,xy,yu⟩ ⟨b,ab,bv⟩ xa
    exact n.2.1 ke (step_silent m ab fa) yu bv (m.2.1 ke fa xy ab xa)
  rintro x y ⟨z,xz,zy⟩ t ft
  exact (m.2.2 xz t ft).trans (n.2.2 zy t ft)

/-- If a change fixes the blank, it fixes every point on the other
    axis. Only comparisons at e and the unchanged f reading are used. -/
theorem cancel_fix_other (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y) (axis : ∀ x, sx_quiet Q f x ↔ Contact.A Q e x)
    (m : StepForward Q e f M) (oo : M o o) (fb : Contact.A Q f b) (br : M b r) :
    Contact.Row Q b r := by
  have eb : sx_quiet Q e b := fun t et bt =>
    (spin_quiet sym).mp ((axis t).mpr (frame_direction.mpr (rw_align et))) b fb (sym _ _ bt)
  have bo : Same Q e b o := fun t et =>
    ⟨fun q => (eb t et q).elim,fun q => (zero t q).elim⟩
  have ro := m.2.1 loop (fun t _ => zero t) br oo bo
  exact both b r ((frame_directional sym).mpr fun t et => (bo t et).trans (ro t et).symm)
    ((frame_directional sym).mpr (m.2.2 br))

/-- A change fixing the blank fixes the entire table. The existing
    unit diagram gives a comparison with the transverse point b
    at the contact d. It determines the row of the first projection. -/
theorem cancel_identity (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (total : ∀ x, ∃ u, LocalStep Q e f x u) (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (axis : ∀ x, sx_quiet Q f x ↔ Contact.A Q e x) (m : StepForward Q e f M)
    (oo : M o o) (xy : M x y) : Contact.Row Q x y := by
  obtain ⟨_,d,de,_,_,a,b,_,_,ea,xa,fb,ab,_⟩ := total x
  obtain ⟨c,ac⟩ := m.1 a
  obtain ⟨r,br⟩ := m.1 b
  have fixed := cancel_fix_other sym loop zero both axis m oo fb br
  have fa := (axis a).mpr ea
  have ec := (axis c).mp (step_silent m ac fa)
  have ba : Same Q d b a := (frame_directional sym).mp (fun t dt => (ab t dt).symm)
  have rc := m.2.1 de fa br ac ba
  have same : Same Q d a c := fun t dt =>
    (ba t dt).symm.trans ((fixed t).trans (rc t dt))
  have row := early_conj_line sym loop run (sym _ _ de)
    (frame_direction.mp ea) (frame_direction.mp ec) same
  have yc := (frame_directional sym).mpr (m.2.1 loop fa xy ac ((frame_directional sym).mp xa))
  exact both x y (fun t et => (xa t et).trans ((row t).trans (yc t et).symm))
    ((frame_directional sym).mpr (m.2.2 xy))

/-- The step followed by the returning change fixes the blank,
    so it is a left inverse on rows. -/
theorem cancel_left (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (m : StepForward Q e f (LocalStep Q e f)) (fe : sx_quiet Q f e)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y) (en : Contact.A Q e n) (no : LocalStep Q e f n o) :
    ∃ N, StepForward Q e f N ∧ N e o ∧
      ∀ x y z, LocalStep Q e f x y → N y z → Contact.Row Q x z := by
  obtain ⟨N,g,eo⟩ := cancel_reverse sym loop run zero m fe en no
  have h := cancel_then m g
  have oe := step_unit loop zero sym m.1 fe
  exact ⟨N,g,eo,fun _ y _ xy yz => cancel_identity sym loop run zero m.1 both
    (fun _ => cancel_axis sym loop run m.1 both fe) h ⟨e,oe,eo⟩ ⟨y,xy,yz⟩⟩

#print axioms cancel_axis
#print axioms cancel_reverse
#print axioms cancel_then
#print axioms cancel_fix_other
#print axioms cancel_identity
#print axioms cancel_left
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
