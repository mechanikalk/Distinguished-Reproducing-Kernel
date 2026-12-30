import RHEarlyAddLaws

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

/-- A single paired change gives all axial additive inverses. The
    predecessor of the blank under the unit slide fixes this change.
    Commutativity of paired changes transports it to every other row. -/
theorem axis_sum_negation (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (slide : Slide Q f T) (oe : T o e) :
    ∃ H G, sc_pair Q H G ∧ ∀ x y, Aligned Q e x → H x y → AxisSum Q f o x y o := by
  obtain ⟨n,no⟩ := slide.toParallel.onto o
  have en := (cover n).resolve_left
    (fun ⟨t,ft,nt⟩ => zero t ((slide.along no t ft).mp nt))
  have live : ¬ Origin Q n := by
    intro zn
    have on' : SameRow Q o n := fun t => ⟨fun h => (zero t h).elim,fun h => (zn t h).elim⟩
    exact zero e ((pmx_row sym (pmx_of slide.toParallel) oe no on' e).mp loop)
  obtain ⟨H,G,p,hn⟩ := (contact_reach sym loop run en).resolve_left live
  have nf : ¬ Origin Q f := fun z => (rot.1.origin fe).mp z e loop
  have off := ge_off sym nf (fun t et => hs_perp_line rot fe (rw_align et))
  have axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H G, pmv_pair Q H G ∧ H e a :=
    fun al => hs_closure_axes zero sym (repeat_closure sym loop run) al
  have row {x} (zx : Origin Q x) : SameRow Q o x :=
    fun t => ⟨fun h => (zero t h).elim,fun h => (zx t h).elim⟩
  refine ⟨H,G,p,?_⟩
  intro x y ex xy
  rcases contact_reach sym loop run ex with zx|⟨A,B,q,ax⟩
  · exact axis_sum_move sym (axis_sum_left o f o) (row zx) (row ((sc_origin p xy).mp zx)) am_refl
  obtain ⟨b,nb⟩ := q.1.1 n
  obtain ⟨z,oz⟩ := q.1.1 o
  have by' := hs_pencil_commute sym rot fe zero slide oe axes off p q hn nb ax xy
  have xb := axis_sum_pair sym zero q (show AxisSum Q f o e n o from ⟨T,slide,oe,no⟩) ax nb oz
  exact axis_sum_move sym xb am_refl by' (am_rev (row ((sc_origin q oz).mp zero)))

/-- Conjugation by the change above preserves sums. Since it also
    gives inverses, the order of the two summands is immaterial. -/
theorem axis_sum_comm (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (ab : AxisSum Q f o a b c) (eb : Aligned Q e b) : AxisSum Q f o b a c := by
  have ea := axis_sum_axis zero cover ab
  have ec := axis_sum_closed sym loop zero rot fe run cover ab eb
  obtain ⟨H,G,p,neg⟩ := axis_sum_negation sym loop zero rot fe run cover slide oe
  obtain ⟨x,ax⟩ := p.1.1 a
  obtain ⟨y,by'⟩ := p.1.1 b
  obtain ⟨z,cz⟩ := p.1.1 c
  have xy := axis_sum_pair sym zero p ab ax by' cz
  obtain ⟨u,au⟩ := axis_sum_total sym loop zero run slide oe ea z
  have oy := axis_sum_join sym loop zero rot fe run cover both (neg _ _ ea ax) xy au
  have uy := axis_sum_single sym loop zero rot fe run cover both oy (axis_sum_left o f y)
  obtain ⟨d,ba⟩ := axis_sum_total sym loop zero run slide oe eb a
  have dz := axis_sum_join sym loop zero rot fe run cover both ba
    (axis_sum_move sym au am_refl am_refl uy) (neg _ _ eb by')
  have dc := axis_sum_cancel sym loop zero rot fe run cover both dz (neg _ _ ec cz)
  exact axis_sum_move sym ba am_refl am_refl dc

/-- Hence two slides in the same direction commute on every row,
    including rows outside the axis. -/
theorem axis_slide_comm (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (m : Slide Q f M) (n : Slide Q f N) (xy : M x y) (yz : N y z) (xu : N x u) (uv : M u v) :
    SameRow Q z v := by
  obtain ⟨a,oa⟩ := m.toParallel.total o
  obtain ⟨b,ob⟩ := n.toParallel.total o
  obtain ⟨c,ac⟩ := n.toParallel.total a
  obtain ⟨d,bd⟩ := m.toParallel.total b
  have ba : AxisSum Q f o b a c := ⟨N,n,ob,ac⟩
  have ab : AxisSum Q f o a b d := ⟨M,m,oa,bd⟩
  have bc := axis_sum_comm sym loop zero rot fe run cover both slide oe ba
    (axis_sum_axis zero cover ab)
  have dc := axis_sum_single sym loop zero rot fe run cover both ab bc
  exact early_slides sym loop zero rot fe run cover both
    (axis_slide_chain m n) ⟨a,oa,ac⟩ (axis_slide_sat (axis_slide_chain n m))
    ⟨d,⟨b,ob,bd⟩,dc⟩ ⟨y,xy,yz⟩ ⟨v,⟨u,xu,uv⟩,am_refl⟩

#print axioms axis_sum_negation
#print axioms axis_sum_comm
#print axioms axis_slide_comm
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
