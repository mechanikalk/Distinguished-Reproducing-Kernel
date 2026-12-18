import RHBlankPoint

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


/-- The new test itself is the perpendicular motion. -/
theorem blank_motion (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (ff : Q f f)
    (roots : ∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (share : ∀ k x, x = k ∨ Origin Q k →
      (Contact.Agree Q k x k ↔ ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u)) :
    hs_perp_motion Q (TestAt Q f e) ∧ TestAt Q f e f e := by
  obtain ⟨run,_,_⟩ := blank_start sym loop roots eq share
  obtain ⟨fe,test⟩ := blank_restore sym loop ff roots eq share
  have one : ∀ x, ∃ u, TurnAt Q f e x u := fun x =>
    (blank_total share x).imp (fun u h => (test x u).mp h)
  obtain ⟨rot,across⟩ := spin_canonical sym loop run ff fe eq one
  refine ⟨⟨⟨blank_total share,?_,?_⟩,?_⟩,blank_forget across⟩
  · intro u
    obtain ⟨x,xu⟩ := rot.1.right u
    exact ⟨x,blank_forget xu⟩
  · intro x y u v xu yv
    exact rot.1.edge ((test x u).mp xu) ((test y v).mp yv)
  intro x u xu
  exact rot.2 x u ((test x u).mp xu)

/-- The same relation transports both directions and agreement
    on them. Any three output names give the same equivalences. -/
theorem blank_readings (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (ff : Q f f)
    (roots : ∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (share : ∀ k x, x = k ∨ Origin Q k →
      (Contact.Agree Q k x k ↔ ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u)) :
    ∀ k x y a u v, TestAt Q f e k a → TestAt Q f e x u → TestAt Q f e y v →
      ((Contact.A Q k x ↔ Contact.A Q a u) ∧
       (Contact.Agree Q k x y ↔ Contact.Agree Q a u v)) := by
  have rot := (blank_motion sym loop ff roots eq share).1
  intro k x y a u v ka xu yv
  exact ⟨frame_direction.trans ((ir_aligned rot.1 ka xu).trans frame_direction.symm),
    ⟨fun h => (frame_directional sym).mpr (hs_turn_same rot.1 ka xu yv
      ((frame_directional sym).mp h)),fun h => (frame_directional sym).mpr
      (hs_turn_same rot.1.flip ka xu yv ((frame_directional sym).mp h))⟩⟩

/-- One step backward is three forward steps, with literal endpoints. -/
theorem blank_inverse (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (ff : Q f f)
    (roots : ∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (share : ∀ k x, x = k ∨ Origin Q k →
      (Contact.Agree Q k x k ↔ ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u)) :
    ∀ x y, TestAt Q f e x y ↔
      ∃ z u, TestAt Q f e y z ∧ TestAt Q f e z u ∧ TestAt Q f e u x := by
  obtain ⟨run,_,_⟩ := blank_start sym loop roots eq share
  obtain ⟨fe,test⟩ := blank_restore sym loop ff roots eq share
  have one : ∀ x, ∃ u, TurnAt Q f e x u := fun x =>
    (blank_total share x).imp (fun u h => (test x u).mp h)
  intro x y
  apply ((test x y).trans (spin_inverse sym loop run ff fe eq one)).trans
  exact ⟨fun ⟨z,u,yz,zu,ux⟩ => ⟨z,u,blank_forget yz,blank_forget zu,blank_forget ux⟩,
    fun ⟨z,u,yz,zu,ux⟩ => ⟨z,u,(test y z).mp yz,(test z u).mp zu,(test u x).mp ux⟩⟩

/-- Recover the original geometry using the column argument. Point
    recognition comes only from comparing both orders with the blank. -/
theorem blank_recover (h : (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
    ∀ k x, x = k ∨ Origin Q k ∨ Origin Q x →
      (Contact.Agree Q k x k ↔ ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u)) :
    DirectionTests Q e := by
  obtain ⟨sym,loop,roots,f,ff,eq,share⟩ := h
  obtain ⟨_,o,zero⟩ := blank_start sym loop roots eq (blank_pre share)
  obtain ⟨rot,across⟩ := blank_motion sym loop ff roots eq (blank_pre share)
  have col := (self_point_iff zero).mp (blank_point zero share)
  exact lift_column ⟨sym,loop,roots,_,f,rot,across,eq⟩
    (fun k ke miss => col k miss e ke)

/-- On the face with a self-contacting unit these tests characterize
    a kernel pair. The last test uses (5) only on the diagonal and
    when one argument is blank. -/
theorem blank_criterion :
    (Q e e ∧ ∃ K L, rax_solution Q e K L) ↔
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
    ∀ k x, x = k ∨ Origin Q k ∨ Origin Q x →
      (Contact.Agree Q k x k ↔ ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u) := by
  refine ⟨?_,fun h => contact_direction_iff.mp (blank_recover h)⟩
  intro sol
  obtain ⟨sym,loop,roots,f,ff,fe,eq,share⟩ := spin_recognition.mp sol
  exact ⟨sym,loop,roots,f,ff,eq,(blank_fixed sym loop ff roots eq).mpr ⟨fe,share⟩⟩

#print axioms blank_motion
#print axioms blank_readings
#print axioms blank_inverse
#print axioms blank_recover
#print axioms blank_criterion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
