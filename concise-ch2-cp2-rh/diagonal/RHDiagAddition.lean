import RHDiagSlide
import RHDiagOrder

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

/-- Invert the unit displacement just once. Equivariance and the
    newly established order law give one negation for the whole axis. -/
theorem diag_negate (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (slide : Slide Q f (LocalStep Q e f))
    (comm : hs_pair_order Q) :
    ∃ H G, sc_pair Q H G ∧ ∀ x y, Contact.A Q e x → H x y → AxisSum Q f o x y o := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  have run := echo_run sym p ee fe
  have quiet := (spin_quiet sym).mpr fe
  have oe := step_unit ee zero sym slide.toParallel.total quiet
  obtain ⟨n,no⟩ := slide.toParallel.onto o
  have en := (cancel_axis sym ee run slide.toParallel.total (lift_two_axes eq) quiet).mp
    (show sx_quiet Q f n from fun t ft h => zero t ((slide.along no t ft).mp h))
  have row {x} (zx : Origin Q x) : SameRow Q o x :=
    fun t => ⟨fun h => (zero t h).elim,fun h => (zx t h).elim⟩
  obtain ⟨_,_,g,hn⟩ := (contact_reach sym ee run (frame_direction.mp en)).resolve_left
    (fun zn => zero e ((pmx_row sym (pmx_of slide.toParallel) oe no (row zn) e).mp ee))
  refine ⟨_,_,g,?_⟩
  intro x y ex xy
  rcases contact_reach sym ee run (frame_direction.mp ex) with zx|⟨_,_,q,ax⟩
  · exact axis_sum_move sym (axis_sum_left o f o) (row zx) (row ((sc_origin g xy).mp zx)) am_refl
  obtain ⟨b,nb⟩ := q.1.1 n
  obtain ⟨z,oz⟩ := q.1.1 o
  have xb := axis_sum_pair sym zero q (show AxisSum Q f o e n o from ⟨_,slide,oe,no⟩) ax nb oz
  exact axis_sum_move sym xb am_refl (comm g q hn nb ax xy)
    (am_rev (row ((sc_origin q oz).mp zero)))

theorem diag_join (single : ∀ {a x u v}, AxisSum Q f o a x u → AxisSum Q f o a x v → SameRow Q u v)
    (ab : AxisSum Q f o a b c) (bx : AxisSum Q f o b x y) (ay : AxisSum Q f o a y z) :
    AxisSum Q f o c x z := by
  obtain ⟨_,m,ma,bc⟩ := ab
  obtain ⟨_,n,nb,xy⟩ := bx
  obtain ⟨u,yu⟩ := m.toParallel.total y
  have uz := single ⟨_,m,ma,yu⟩ ay
  exact ⟨_,axis_slide_chain n (axis_slide_sat m),⟨b,nb,c,bc,am_refl⟩,y,xy,u,yu,uz⟩

/-- Axis addition is commutative before any turn off the diagonal
    has been constructed. Negation preserves sums and gives inverses. -/
theorem diag_add (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (slide : Slide Q f (LocalStep Q e f))
    (comm : hs_pair_order Q)
    (ea : Contact.A Q e a) (eb : Contact.A Q e b) (ab : AxisSum Q f o a b c) :
    AxisSum Q f o b a c := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  have run := echo_run sym p ee fe
  have quiet := (spin_quiet sym).mpr fe
  have oe := step_unit ee zero sym slide.toParallel.total quiet
  have single : ∀ {a x u v}, AxisSum Q f o a x u → AxisSum Q f o a x v → SameRow Q u v :=
    fun {_ _ _ _} => diag_single r zero ee fe eq
  have ec : Contact.A Q e c := by
    obtain ⟨_,m,_,bc⟩ := ab
    have axis (i : X) := cancel_axis (x:=i) sym ee run slide.toParallel.total (lift_two_axes eq) quiet
    exact (axis c).mp (fun t ft h => (axis b).mpr eb t ft ((m.along bc t ft).mpr h))
  obtain ⟨_,_,g,neg⟩ := diag_negate r zero ee fe eq slide comm
  obtain ⟨x,ax⟩ := g.1.1 a
  obtain ⟨y,by'⟩ := g.1.1 b
  obtain ⟨z,cz⟩ := g.1.1 c
  have xy := axis_sum_pair sym zero g ab ax by' cz
  obtain ⟨u,au⟩ := axis_sum_total sym ee zero run slide oe (frame_direction.mp ea) z
  have oy := diag_join single (neg _ _ ea ax) xy au
  have uy := single oy (axis_sum_left o f y)
  obtain ⟨d,ba⟩ := axis_sum_total sym ee zero run slide oe (frame_direction.mp eb) a
  have dz := diag_join single ba (axis_sum_move sym au am_refl am_refl uy) (neg _ _ eb by')
  obtain ⟨_,m,ma,xo⟩ := dz
  obtain ⟨_,n,nb,yo⟩ := neg _ _ ec cz
  obtain ⟨v,va⟩ := n.toParallel.onto d
  have ov := single (x:=d) ⟨_,axis_slide_back m,xo,ma⟩ ⟨_,axis_slide_back n,yo,va⟩
  exact axis_sum_move sym ba am_refl am_refl (pmx_row sym (pmx_of n.toParallel) va nb (am_rev ov))

#print axioms diag_negate
#print axioms diag_join
#print axioms diag_add
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
