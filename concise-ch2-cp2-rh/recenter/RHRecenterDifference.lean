import RHRecenterInputs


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

/-- A single joint projection keeps the additive increment. Its
    projected pair lies on one axis, so subtraction there suffices. -/
theorem recenter_project (s : rax_solution Q e K L) (ee : Q e e)
    (kk : Q k k) (ka : Contact.A Q k a) (kb : Contact.A Q k b)
    (link : ProjectionLink Q k x y a b) (c : X) :
    IntrinsicSum Q c x y ↔ IntrinsicSum Q c a b := by
  obtain ⟨U,V,other⟩ := (act_loop s ee).mpr kk
  obtain ⟨o,_,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp other)
  have g := an_group w
  obtain ⟨d,ad⟩ := g.reversible.onto a b
  have kd := frame_direction.mpr (az_diff_axis w (frame_direction.mp ka) (frame_direction.mp kb) ad)
  have add := (transit_value (Q:=Q) (e:=k) ⟨kk,U,V,other⟩).2
  have start := (add o d a b g.origin kd).mpr (an_swap w ad)
  have dx := (add o d x y g.origin kd).mp (transit_join start (transit_rev link))
  constructor
  · intro cx
    have dc := g.cancel (an_swap w dx) (an_swap w cx) am_refl
    exact (ag_rows w dc am_refl am_refl).mp (an_swap w ad)
  intro ca
  have dc := g.cancel ad (an_swap w ca) am_refl
  exact (ag_rows w dc am_refl am_refl).mp dx

theorem recenter_measure (s : rax_solution Q e K L) (ee : Q e e)
    (link : PairLink Q x y u v) (c : X) :
    IntrinsicSum Q c x y ↔ IntrinsicSum Q c u v := by
  apply link (IntrinsicSum Q c)
  intro k kk f i fi off d r t a b dk rt ka kb ra tb
  exact recenter_project s ee kk ka kb (transit_edge fi off dk rt ka kb ra tb) c

/-- Every increment lies on some normalized axis. The witness
    disappears on passing to the relation on pairs. -/
theorem recenter_axis (s : rax_solution Q e K L) (ee : Q e e) (a : X) :
    ∃ k, Q k k ∧ Contact.A Q k a := by
  obtain ⟨_,_,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  obtain ⟨b,V,d,ab,eb⟩ := rs_turns w (ra_origin w) a
  obtain ⟨k,ke⟩ := d.right e
  exact ⟨k,(d.edge ke ke).mpr ee,frame_direction.mpr ((ir_aligned d ke ab).mpr eb)⟩

/-- The graph of addition on the whole space. Both summands
    may be off the originally marked direction. -/
theorem recenter_sum (s : rax_solution Q e K L) (ee : Q e e) :
    ∀ o a x y, Origin Q o → (PairLink Q o a x y ↔ IntrinsicSum Q a x y) := by
  intro o a x y zero
  constructor
  · intro link
    obtain ⟨_,_,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
    exact (recenter_measure s ee link a).mp ((an_group w).reversible.toProbeSum.zero zero a).2
  intro add
  obtain ⟨k,kk,ka⟩ := recenter_axis s ee a
  have read := (transit_value (Q:=Q) (e:=k) ⟨kk,(act_loop s ee).mpr kk⟩).2
  exact recenter_local kk ((read o a x y zero ka).mpr add)

/-- Being linked through arbitrary changes of reference has
    exactly the force of having the same difference. -/
theorem recenter_difference (s : rax_solution Q e K L) (ee : Q e e) :
    ∀ x y u v, PairLink Q x y u v ↔ ∃ a, IntrinsicSum Q a x y ∧ IntrinsicSum Q a u v := by
  obtain ⟨o,_,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  have g := an_group w
  intro x y u v
  constructor
  · intro link
    obtain ⟨a,xa⟩ := g.reversible.onto x y
    exact ⟨a,an_swap w xa,(recenter_measure s ee link a).mp (an_swap w xa)⟩
  rintro ⟨a,ax,au⟩
  exact recenter_join (recenter_rev ((recenter_sum s ee o a x y g.origin).mpr ax))
    ((recenter_sum s ee o a u v g.origin).mpr au)

#print axioms recenter_project
#print axioms recenter_measure
#print axioms recenter_axis
#print axioms recenter_sum
#print axioms recenter_difference
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
