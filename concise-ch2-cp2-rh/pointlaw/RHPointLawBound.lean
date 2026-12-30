import RHPointLawThree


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
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}
/-- Reversing both pairs keeps the projections. -/
theorem pointlaw_flip (link : PairLink Q x y u v) : PairLink Q y x v u :=
  fun B stable => link (fun a b => B b a)
    (fun e ee f i fi off k r s a b ke rs ea eb ra sb =>
      stable e ee f i fi off k s r b a ke (fun t h => (rs t h).symm) eb ea sb ra)

/-- An increment is represented by a path of length three, even
    when the inputs are both off its axis. -/
theorem pointlaw_axis (sol : Q e e ∧ ∃ K L, rax_solution Q e K L)
    (blank : Origin Q z) (ea : Contact.A Q e a) (add : IntrinsicSum Q a x y) :
    ThreeProjections Q a z y x := by
  obtain ⟨cells,fixed,quiet,_⟩ := finish_necessary sol
  obtain ⟨sym,ee,_,resolve,_⟩ := reread_recover ⟨cells,fixed,quiet⟩
  have whole := (self_return_iff.mp cells).2.2
  obtain ⟨_,_,_,s⟩ := sol
  have dirs := contact_directions s ee
  obtain ⟨_,_,run,_,R,_,f,_,tr,fe,ej,jj,off,both,⟨_,d,m,fd,de⟩,_⟩ := contact_directions s ee
  obtain ⟨rot,o,T,zero,slide,oe,cover⟩ := early_prepare sym ee whole tr fe ej jj off both m fd de
  have ff := (rot.1.edge fe fe).mpr ee
  have df := (m.2.2 fd f (.inl rfl)).mp ff
  have axis := local_polar sym ee whole rot fe both
  obtain ⟨_,n,za,xy⟩ := (axis_sum_iff dirs blank rot fe).mpr ⟨frame_direction.mp ea,add⟩
  exact pointlaw_three sym ee whole blank rot fe de df axis n za xy

theorem pointlaw_bounded (s : rax_solution Q e K L) (ee : Q e e) (zero : Origin Q o) :
    ThreeProjections Q d o x y ↔ PairLink Q d o x y := by
  refine ⟨pointlaw_link,?_⟩
  intro link
  have add := (recenter_sum s ee o d y x zero).mp (pointlaw_flip link)
  obtain ⟨a,aa,ad⟩ := recenter_axis s ee d
  exact pointlaw_axis ⟨aa,(act_loop s ee).mpr aa⟩ zero ad add

/-- In the solution the stability test follows for every blank
    and increment. Only this direction of the equivalence uses addition. -/
theorem pointlaw_invariant (s : rax_solution Q e K L) (ee : Q e e) (zero : Origin Q o)
    (edge : JointProjection Q x y a b) :
    ThreeProjections Q d o x y ↔ ThreeProjections Q d o a b := by
  have l := pointlaw_edge edge
  exact (pointlaw_bounded s ee zero).trans
    ((Iff.intro (fun p => recenter_join p l) (fun p => recenter_join p (recenter_rev l))).trans
      (pointlaw_bounded s ee zero).symm)

#print axioms pointlaw_flip
#print axioms pointlaw_axis
#print axioms pointlaw_bounded
#print axioms pointlaw_invariant
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
