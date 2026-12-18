import RHEarlyRigid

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


/-- One entry of a total compatible probe supplies two-sided inverse
    laws for its two partial evaluations. The probe is not assumed
    commutative, associative or cancellative. -/
theorem early_inverse {W : X → X → X → Prop}
    (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (probe : ProbeSum Q W) (back : W e b o) :
    (∀ x y, W e x y → Same Q f x y) ∧
    (∀ x y, W x b y → Same Q f x y) ∧
    (∀ x y z, W e x y → W y b z → SameRow Q x z) ∧
    (∀ x y z, W x b y → W e y z → SameRow Q x z) := by
  let M := W e
  let N := fun x y => W x b y
  have nf : ¬ Origin Q f := fun z => (rot.1.origin fe).mp z e loop
  have oe : Same Q f o e := fun t ft =>
    ⟨fun h => (zero t h).elim,fun h =>
      (rot.2 f e fe t (total_aligned_flip (rw_align ft)) (sym _ _ h)).elim⟩
  have bo : Same Q f b o := probe.compatible nf oe (fun _ _ => Iff.rfl)
    (probe.zero zero b).1 back
  have mf {x y : X} (h : M x y) : Same Q f x y :=
    probe.compatible nf oe (fun _ _ => Iff.rfl) (probe.zero zero x).1 h
  have nf' {x y : X} (h : N x y) : Same Q f x y :=
    probe.compatible nf (fun _ _ => Iff.rfl) (fun t ft => (bo t ft).symm) (probe.zero zero x).2 h
  have mp : ∀ {k x y u v}, ¬ Origin Q k → M x u → M y v → Same Q k x y → Same Q k u v :=
    fun nk h g sm => probe.compatible nk (fun _ _ => Iff.rfl) sm h g
  have np : ∀ {k x y u v}, ¬ Origin Q k → N x u → N y v → Same Q k x y → Same Q k u v :=
    fun nk h g sm => probe.compatible nk sm (fun _ _ => Iff.rfl) h g
  have ma : ∀ x, ∃ y, M x y := probe.total e
  have na : ∀ x, ∃ y, N x y := fun x => probe.total x b
  have m : ContactForward Q f M := ⟨ma,mp,mf⟩
  have n : ContactForward Q f N := ⟨na,np,nf'⟩
  exact ⟨fun _ _ => mf,fun _ _ => nf',
    fun _ _ _ => early_cancel sym loop zero rot fe run cover both m n (probe.zero zero e).2 back,
    fun _ _ _ => early_cancel sym loop zero rot fe run cover both n m (probe.zero zero b).1 back⟩

#print axioms early_inverse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
