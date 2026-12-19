import RHProbeStep
import RHGapCount
import RHSixClass

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}

variable {A B C E G H I J N U V W Y Z : X}

/-- Iterate the same two readings on the two identity columns.
    No shift, prime norm, numerical update or boundary condition
    occurs in the walk. Each edge can use a different unit frame. -/
def ProbeWalk (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (i d a u h v g : X) : Prop :=
  ∀ R : X → X → X → X → X → Prop, R e e o o e →
    (∀ q U H V G m p b x j y k, R q U H V G →
      PrimeEquation Q e o i p → am_mul Q e o p q m → PlaneFrame Q e o e e b →
      PrimeProbe Q e o K L b d p U H x → PrimeProbe Q e o K L b d o U H j →
      PrimeProbe Q e o K L b d p V G y → PrimeProbe Q e o K L b d o V G k →
      R m x j y k) → R a u h v g

/-- Ordinary diagonal sum in the identity basis. -/
def ProbeTrace (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (i d a t : X) : Prop :=
  ∃ u h v g, ProbeWalk Q e o K L i d a u h v g ∧ IntrinsicSum Q u g t

theorem probe_walk_step (path : ProbeWalk Q e o K L i d q u h v g)
    (hp : PrimeEquation Q e o i p) (pq : am_mul Q e o p q m)
    (fr : PlaneFrame Q e o e e b)
    (left : PrimeProbe Q e o K L b d p u h x ∧ PrimeProbe Q e o K L b d o u h j)
    (right : PrimeProbe Q e o K L b d p v g y ∧ PrimeProbe Q e o K L b d o v g k) :
    ProbeWalk Q e o K L i d m x j y k :=
  fun R start step => step q u h v g m p b x j y k (path R start step)
    hp pq fr left.1 left.2 right.1 right.2

/-- Adding the second column to the first converts the identity basis
    to the earlier flux basis, on the same sequence of edges. -/
theorem probe_to_columns (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (dd : am_mul Q e o d d z) (walk : ProbeWalk Q e o K L i d a u h v g) :
    Gaussian Q e o i a ∧ ¬ SameRow Q a o ∧
    Aligned Q e u ∧ Aligned Q e h ∧ Aligned Q e v ∧ Aligned Q e g ∧
    ∃ U H, IntrinsicSum Q u v U ∧ IntrinsicSum Q h g H ∧ Columns Q e o S K L z a U H v g := by
  have grp := an_group w
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  have add : ∀ {x y t}, IntrinsicSum Q x y t → Combination Q e o e e x y t :=
    fun {_ _ _} ab => ⟨_,_,am_one_left,am_one_left,ab⟩
  refine walk (fun a u h v g => Gaussian Q e o i a ∧ ¬ SameRow Q a o ∧
    Aligned Q e u ∧ Aligned Q e h ∧ Aligned Q e v ∧ Aligned Q e g ∧
    ∃ U H, IntrinsicSum Q u v U ∧ IntrinsicSum Q h g H ∧ Columns Q e o S K L z a U H v g)
    ⟨(unit_one w hi).1,am_one_live w,am_unit,am_null w,am_null w,am_unit,
     e,e,(zero e).2,(zero e).1,fun _ base _ => base⟩ ?_
  rintro q u h v g m p b x j y k ⟨hq,nq,ru,rh,rv,rg,U,H,uv,hg,path⟩ hp pq fr xp jo yp ko
  obtain ⟨n,pn,_⟩ := gaussian_norm w hi hp.1
  have edge := residual_prime_edge w hi eq k' l' hp hq nq pq pn
  have one := (probe_step_iff w k' l' fr fr dd pn ru rh).mp ⟨xp,jo⟩
  have two := (probe_step_iff w k' l' fr fr dd pn rv rg).mp ⟨yp,ko⟩
  obtain ⟨rx,rj⟩ := norm_step_axes w ru rh one
  obtain ⟨ry,rk⟩ := norm_step_axes w rv rg two
  obtain ⟨X',xy⟩ := grp.reversible.toProbeSum.total x y
  obtain ⟨J,jk⟩ := grp.reversible.toProbeSum.total j k
  exact ⟨gaussian_mul w hi hp.1 hq pq,aq_live w pq hp.2.1 nq,rx,rj,ry,rk,X',J,xy,jk,
    columns_step path edge (combine_step w one two (add uv) (add hg) (add xy) (add jk)) two⟩

/-- Subtract the second column to recover a walk of pure comparisons.
    Every reading edge supplies a prime of exactly that norm. -/
theorem columns_to_probe (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (dd : am_mul Q e o d d z) (col : Columns Q e o S K L z a U H v g) :
    Aligned Q e U ∧ Aligned Q e H ∧ Aligned Q e v ∧ Aligned Q e g ∧
    ∃ u h, IntrinsicSum Q u v U ∧ IntrinsicSum Q h g H ∧ ProbeWalk Q e o K L i d a u h v g := by
  have grp := an_group w
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨r,er,_⟩ := grp.inverse e
  have sub : ∀ {x y t}, IntrinsicSum Q t y x → Combination Q e o e r x y t := by
    intro x y t ty
    obtain ⟨s,ys,_⟩ := grp.inverse y
    exact ⟨x,s,am_one_left,sign_mul w er ys,ro_back w ty ys⟩
  obtain ⟨b,fr,_⟩ := frame_complete w (ap_scalar w am_unit) (am_one_live w)
  refine col (fun a U H v g => Aligned Q e U ∧ Aligned Q e H ∧
    Aligned Q e v ∧ Aligned Q e g ∧
    ∃ u h, IntrinsicSum Q u v U ∧ IntrinsicSum Q h g H ∧ ProbeWalk Q e o K L i d a u h v g)
    ⟨am_unit,am_unit,am_null w,am_unit,e,o,(zero e).2,(zero e).1,fun _ base _ => base⟩ ?_
  rintro q U H v g m n X' J y k ⟨rU,rH,rv,rg,u,h,uv,hg,path⟩ edge one two
  obtain ⟨_,_,p,hp,pq,pn⟩ := gap_count w hi eq k' l' edge
  obtain ⟨x,yx⟩ := grp.reversible.onto y X'
  obtain ⟨j,kj⟩ := grp.reversible.onto k J
  have xy := an_swap w yx
  have jk := an_swap w kj
  have first := combine_step w one two (sub uv) (sub hg) (sub xy) (sub jk)
  obtain ⟨rX,rJ⟩ := norm_step_axes w rU rH one
  obtain ⟨ry,rk⟩ := norm_step_axes w rv rg two
  have ru := az_diff_axis w rv rU (an_swap w uv)
  have rh := az_diff_axis w rg rH (an_swap w hg)
  exact ⟨rX,rJ,ry,rk,x,j,xy,jk,probe_walk_step path hp pq fr
    ((probe_step_iff w k' l' fr fr dd pn ru rh).mpr first)
    ((probe_step_iff w k' l' fr fr dd pn rv rg).mpr two)⟩

theorem probe_trace_iff (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (dd : am_mul Q e o d d z) :
    ProbeTrace Q e o K L i d a t ↔ PathTrace Q e o S K L z a t := by
  have grp := an_group w
  constructor
  · rintro ⟨u,h,v,g,walk,ug⟩
    obtain ⟨_,_,_,_,_,_,U,H,uv,_,col⟩ := probe_to_columns w hi eq k' l' dd walk
    obtain ⟨r,gr⟩ := grp.reversible.onto g v
    exact ⟨U,H,v,g,col,r,an_swap w gr,defect_assoc w ug gr uv⟩
  rintro ⟨U,H,v,g,col,r,rg,tr⟩
  obtain ⟨_,_,_,_,u,h,uv,_,walk⟩ := columns_to_probe w hi eq k' l' dd col
  obtain ⟨s,ug⟩ := grp.reversible.toProbeSum.total u g
  have st := grp.cancel (an_swap w (defect_assoc w ug (an_swap w rg) uv)) (an_swap w tr) am_refl
  exact ⟨u,h,v,g,walk,(ag_rows w am_refl am_refl st).mp ug⟩

#print axioms ProbeWalk
#print axioms ProbeTrace
#print axioms probe_walk_step
#print axioms probe_to_columns
#print axioms columns_to_probe
#print axioms probe_trace_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
