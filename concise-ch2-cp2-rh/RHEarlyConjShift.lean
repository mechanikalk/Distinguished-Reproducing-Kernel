import RHEarlyConjPoint

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}


/-- Move one component, turn, move the other component and turn
    back. Each of the two readings follows its own slide. -/
theorem early_conj_shift (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (m : Slide Q f M) (n : Slide Q f N)
    (xy : R x y) (ax : Same Q e a x) (by' : Same Q e b y) (ac : M a c) (bk : N b k) :
    ∃ z w, R z w ∧ Same Q e c z ∧ Same Q e k w ∧ ∃ i j, M x i ∧ R i j ∧ N j w := by
  obtain ⟨i,xi⟩ := m.toParallel.total x
  obtain ⟨j,ij⟩ := rot.1.left i
  obtain ⟨w,jw⟩ := n.toParallel.total j
  obtain ⟨z,zw⟩ := rot.1.right w
  have ne : ¬ Origin Q e := fun q => q e loop
  have ci := (m.toParallel.compare ne ac xi).mp ax
  have iz := early_conj_along sym loop rot fe run cover n ij zw jw
  have yj := hs_turn_same rot.1 fe xy ij (m.along xi)
  have bj : Same Q e b j := fun t et => (by' t et).trans (yj t et)
  exact ⟨z,w,zw,fun t et => (ci t et).trans (iz t et),
    (n.toParallel.compare ne bk jw).mp bj,i,j,xi,ij,jw⟩

/-- The combined change preserves agreement in every live
    direction, including the one perpendicular to the corner. -/
theorem early_conj_parallel (rot : hs_perp_motion Q R)
    (m : Slide Q f M) (n : Slide Q f N) (nd : ¬ Origin Q d)
    (zw : R z w) (uv : R u v)
    (xz : ∃ i j, M x i ∧ R i j ∧ N j w)
    (yu : ∃ i j, M y i ∧ R i j ∧ N j v)
    (xy : Same Q d x y) : Same Q d z u := by
  obtain ⟨i,j,xi,ij,jw⟩ := xz
  obtain ⟨k,l,yk,kl,lv⟩ := yu
  obtain ⟨s,ds⟩ := rot.1.left d
  have ns : ¬ Origin Q s := fun h => nd ((rot.1.origin ds).mpr h)
  have jl := hs_turn_same rot.1 ds ij kl ((m.toParallel.compare nd xi yk).mp xy)
  exact hs_turn_same rot.1.flip ds zw uv ((n.toParallel.compare ns jw lv).mp jl)

/-- When the two displacements are conjugate, the combined change
    takes the blank to a point on the common silent line. -/
theorem early_conj_origin (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (slide : Slide Q f N) (oe : N o e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (fp : N f p) (pd : R p d) (ea : Aligned Q e a) (ab : RawRead Q e a e b)
    (m : Slide Q f M) (g : Slide Q f G) (oa : M o a) (ob : G o b) :
    ∃ z w, R z w ∧ Same Q d z o ∧ ∃ i j, M o i ∧ R i j ∧ G j w := by
  obtain ⟨r,or'⟩ := rot.1.left o
  have zr := (rot.1.origin or').mp zero
  have er : Same Q e o r := fun t _ =>
    ⟨fun h => (zero t h).elim,fun h => (zr t h).elim⟩
  obtain ⟨z,w,zw,az,bw,move⟩ :=
    early_conj_shift sym loop rot fe run cover m g or' (fun _ _ => Iff.rfl) er oa ob
  obtain ⟨c,x,y,ac,xy,ax,cy,quiet⟩ := early_conj_point sym loop zero rot fe slide oe run fp pd ea
  have cb := raw_unique sym loop run ac ab
  have wy : Same Q e w y := fun t et => (bw t et).symm.trans ((cb t).symm.trans (cy t et))
  have zx := both z x ((frame_directional sym).mpr (fun t et => (az t et).symm.trans (ax t et)))
    ((frame_directional sym).mpr (hs_turn_same rot.1.flip fe zw xy wy))
  exact ⟨z,w,zw,fun t dt => (zx t).trans (quiet t dt),move⟩

#print axioms early_conj_shift
#print axioms early_conj_parallel
#print axioms early_conj_origin
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
