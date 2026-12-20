import BranchInquiryChoice

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q M D P R S T : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c d n t u v x y z : X}

variable {A B U V W : X → X → Prop} {i j k m : X}
variable {F G H : (X → X → Prop) → Prop} {l p q h : X}
variable {Y Z C E : X → X → Prop}

/-- The doubled unit has two distinct neighbors in
    contact with each other. The construction recovers the other
    two rows by fixing their common first coordinate. -/
theorem branch_inquiry_encounter (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let triangle := fun x y z => Q x y ∧ Q x z ∧ Q y z ∧
      ¬ SameRow Q x y ∧ ¬ SameRow Q x z ∧ ¬ SameRow Q y z
    ∀ x, IntrinsicSum Q e e x → ∃ y z, triangle x y z := by
  intro triangle
  intro x two
  have g := an_group w
  have sum := g.reversible.toProbeSum
  have zero := sum.zero (ra_origin w)
  have hx : rc_count Q e o x := rc_succ (rc_succ (rc_null am_refl) (zero e).1) two
  have ax := an_sum_axis w am_unit am_unit two
  have live := roc_live w (rc_succ (rc_null am_refl) (zero e).1) two
  have ex := ap_swap w (ap_scalar w ax) (ap_star_add w am_star_one am_star_one two two)
  have xf := (ap_coordinates (b:=o) (f:=f) w (zero x).2 am_zero_left ax).2
  have fx := ap_swap w xf am_star_zero
  have xx : ¬ Q x x := by
    intro loop
    obtain ⟨u,dbl⟩ := sum.total x x
    have lt := (roc_gap w hx (branch_add w hx hx dbl)).mpr ⟨x,hx,live,dbl⟩
    exact ro_strict w (ro_trans w (roc_next w two) lt)
      (ap_unique w ((branch_entry w ee _ _).mp loop) (ap_add w ex ex two dbl))
  obtain ⟨a,aa,_,_,_,ax1,_⟩ := am_inverse w ax live
  have contact := ap_linear w ex (am_one_right w aa) ax1
  obtain ⟨y,af⟩ := sum.total a f
  have xy := w.1 _ _ ((branch_entry w ee _ _).mpr (ap_add w contact fx af (zero e).2))
  have yf := (ap_coordinates w af am_one_left aa).2
  have fy := ap_swap w yf am_star_one
  have fyHit := (branch_entry w ee _ _).mpr fy
  have ff := (branch_entry w ee _ _).mpr ((ap_coordinates w (zero f).1 am_one_left (am_null w)).2)
  have apart : ¬ SameRow Q f y := fun eq =>
    am_one_live w (ap_unique w ((branch_entry w ee _ _).mp ((eq x).mpr (w.1 _ _ xy))) fx)
  have yy : ¬ Q y y := fun h =>
    apart (branch_unique w ee apart ff (w.1 _ _ fyHit) fyHit h)
  obtain ⟨p,ay,_⟩ := ap_total w a y
  obtain ⟨m,pm,_⟩ := g.inverse p
  obtain ⟨n,en,_⟩ := g.inverse e
  obtain ⟨q,mq⟩ := sum.total m e
  have pq := az_rotate w pm mq (zero e).1
  have aq := an_sum_axis w (am_closed w ((an_left w en).mpr pm) ay.1) am_unit mq
  obtain ⟨v,qf,_⟩ := am_total w aq f
  obtain ⟨z,av⟩ := sum.total a v
  have xz := w.1 _ _ ((branch_entry w ee _ _).mpr
    (ap_add w contact (ap_linear w fx qf (am_zero_right w aq)) av (zero e).2))
  have yz := w.1 _ _ ((branch_entry w ee _ _).mpr
    (ap_add w ay (ap_linear w fy qf (am_one_right w aq)) av pq))
  exact ⟨y,z,xy,xz,yz,fun eq => xx ((eq x).mpr (w.1 _ _ xy)),
    fun eq => xx ((eq x).mpr (w.1 _ _ xz)),fun eq => yy ((eq y).mpr (w.1 _ _ yz))⟩

#print axioms branch_inquiry_encounter
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
