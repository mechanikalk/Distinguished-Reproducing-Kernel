import RHStepFixed
import RHEarlyJoint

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


/-- Construct the common comparison data without point recognition,
    the four-cycle, a solution, or an assumed metric. -/
theorem step_common (geo : (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧
    (∀ x y, Contact.Row Q x y ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u) ∧
    (∀ k x a u v, Q k e → sx_quiet Q f a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) ∧
    ∀ x, (∃ u, TestAt Q f e x u) ∧ ∀ u, TestAt Q f e x u → Origin Q u → Origin Q x) :
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧ WholeReading Q e ∧
    ∃ R S f j, ContactTransport Q R S ∧ R f e ∧ R e j ∧ Q j j ∧
      (∀ x u, R x u → ∀ y, Contact.A Q y x → ¬ Q y u) ∧
      (∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y) ∧
      ∃ M y, ContactForward Q f M ∧ M f y ∧ Q y e := by
  obtain ⟨sym,loop,roots,f,ff,rows,ax,flow⟩ := geo
  have share := (blank_flow sym).mpr flow
  obtain ⟨run,o,zero⟩ := step_start sym loop roots (step_total rows) share
  have eq := (step_restore sym loop ff roots rows ax share).2
  obtain ⟨rot,fe⟩ := blank_motion sym loop ff roots eq share
  have whole := lift_whole sym loop run rot fe eq
  obtain ⟨j,ej⟩ := rot.1.left e
  obtain ⟨_,d,de,df,_⟩ := step_total rows e
  exact ⟨sym,loop,whole,_,_,f,j,contact_transport rot.1,fe,ej,((rot.1.edge ej ej).mp loop),
    fun x u xu y yx => rot.2 x u xu y (frame_direction.mp yx),step_both rows,
    _,d,lift_step sym eq,⟨d,de,df,local_hit sym loop zero rot fe de df⟩,de⟩

/-- The forward implication needs no solution or coordinate frame.
    A vanishing raw diagonal makes x look blank in its own direction. -/
theorem step_live_diagonal (geo : (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧
    (∀ x y, Contact.Row Q x y ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u) ∧
    (∀ k x a u v, Q k e → sx_quiet Q f a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) ∧
    ∀ x, (∃ u, TestAt Q f e x u) ∧ ∀ u, TestAt Q f e x u → Origin Q u → Origin Q x)
    (fixed : ∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) :
    ∀ x a, Q x e → RawRead Q e x x a → Origin Q a → False := by
  obtain ⟨sym,loop,roots,f,ff,rows,ax,flow⟩ := geo
  have share := (blank_flow sym).mpr flow
  obtain ⟨run,o,zero⟩ := step_start sym loop roots (step_total rows) share
  have eq := (step_restore sym loop ff roots rows ax share).2
  obtain ⟨rot,fe⟩ := blank_motion sym loop ff roots eq share
  have cover := lift_cover sym loop run rot fe eq
  have point := (step_fixed zero).mp fixed
  intro x a xe read z
  have silent := early_diag_silent sym loop z rot fe run cover xe read
  have row := (point x a).mpr ⟨.inr (fun ⟨t,_,at'⟩ => z t at'),
    fun t xt => ((frame_directional sym).mpr silent t xt).symm⟩
  exact z e ((row e).mpr xe)

/-- The same motion carries both adjoint laws before constructing
    either of the two numerical tables. -/
theorem step_operators (geo : (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧
    (∀ x y, Contact.Row Q x y ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u) ∧
    (∀ k x a u v, Q k e → sx_quiet Q f a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) ∧
    ∀ x, (∃ u, TestAt Q f e x u) ∧ ∀ u, TestAt Q f e x u → Origin Q u → Origin Q x)
    (fixed : ∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) :
    ∃ o H i n b, Origin Q o ∧ Contact.Paired Q H H ∧
      H e i ∧ H i n ∧ H n b ∧ H b e ∧ ¬ Contact.Row Q e n ∧
      (∀ x y z, H x y → H y z → IntrinsicSum Q x z o) ∧
      (∀ x y u v a c, H x u → H y v → RawRead Q e u y a → RawRead Q e x v c →
        IntrinsicSum Q a c o) ∧
      (∀ x y u v r s, H x u → H u r → H y v → H v s → ∀ a,
        RawRead Q e r y a ↔ RawRead Q e x s a) := by
  have common := step_common geo
  have turn := (early_alternatives common).2.2.mp (step_live_diagonal geo fixed)
  obtain ⟨o,H,_,i,n,b,z,p,_,ei,hn,nb,be,ne,_,_,half,skew,self,_⟩ := early_joint common turn
  exact ⟨o,H,i,n,b,z,p,ei,hn,nb,be,ne,half,skew,self⟩

/-- One common background lets the fixed point, raw diagonal and
    four-cycle decide exactly the same question. -/
theorem step_cycle (geo : (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧
    (∀ x y, Contact.Row Q x y ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u) ∧
    (∀ k x a u v, Q k e → sx_quiet Q f a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) ∧
    ∀ x, (∃ u, TestAt Q f e x u) ∧ ∀ u, TestAt Q f e x u → Origin Q u → Origin Q x) :
    ((∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ↔ (∀ x a, Q x e → RawRead Q e x x a → Origin Q a → False)) ∧
    ((∀ x a, Q x e → RawRead Q e x x a → Origin Q a → False) ↔ ∃ H i n b, Contact.Paired Q H H ∧ H e i ∧ H i n ∧ H n b ∧ H b e ∧
      ¬ Contact.Row Q e n) := by
  have common := step_common geo
  have alt := (early_alternatives common).2.2
  have back := step_frontier geo
  refine ⟨?_,alt⟩
  exact ⟨step_live_diagonal geo,
    fun diag => back.mp (early_solution.mpr ⟨common,alt.mp diag⟩).2⟩

#print axioms step_common
#print axioms step_live_diagonal
#print axioms step_operators
#print axioms step_cycle
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
