import RHPrime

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

variable {S : X → Prop}

/-- The scalar quotient is required to belong to the recovered lattice. -/
def Divides (Q : X → X → Prop) (e o i a b : X) : Prop :=
  ∃ u, Gaussian Q e o i u ∧ am_mul Q e o a u b

/-- Closure under addition and multiplication by lattice scalars. -/
def LinearSet (Q : X → X → Prop) (e o i : X) (S : X → Prop) : Prop :=
  (∀ ⦃x y z⦄, S x → S y → IntrinsicSum Q x y z → S z) ∧
  ∀ ⦃x y z⦄, Gaussian Q e o i x → S y → am_mul Q e o x y z → S z

theorem lattice_linear (w : rw_marked Q e o f M D P) (hi : Turn Q e o i) :
    LinearSet Q e o i (Gaussian Q e o i) :=
  ⟨fun ⦃_ _ _⦄ => gaussian_add w,fun ⦃_ _ _⦄ => gaussian_mul w hi⟩

theorem divides_self (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (ha : Gaussian Q e o i a) : Divides Q e o i a a :=
  ⟨e,(unit_one w hi).1,am_one_right w (gaussian_axis w ha)⟩

theorem divides_trans (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (ab : Divides Q e o i a b) (bc : Divides Q e o i b c) : Divides Q e o i a c := by
  obtain ⟨x,hx,ax⟩ := ab
  obtain ⟨y,hy,by'⟩ := bc
  obtain ⟨z,xy,_⟩ := am_total w (gaussian_axis w hx) y
  obtain ⟨t,az,_⟩ := am_total w (ad_axis w ax) z
  exact ⟨z,gaussian_mul w hi hx hy xy,
    am_move w az am_refl am_refl (am_rev (am_assoc w ax xy by' az))⟩

theorem linear_push (w : rw_marked Q e o f M D P) (lin : LinearSet Q e o i S) (d : X) :
    LinearSet Q e o i (fun x => ∃ u, S u ∧ am_mul Q e o d u x) := by
  constructor
  · rintro x y z ⟨u,hu,du⟩ ⟨v,hv,dv⟩ xy
    obtain ⟨r,uv⟩ := (an_group w).reversible.toProbeSum.total u v
    obtain ⟨s,dr,_⟩ := am_total w (ad_axis w du) r
    exact ⟨r,lin.1 hu hv uv,
      am_move w dr am_refl am_refl ((an_group w).single (ag_distrib w uv du dv dr) xy)⟩
  rintro x y z hx ⟨v,hv,dv⟩ xy
  obtain ⟨u,xv,_⟩ := am_total w (ad_axis w xy) v
  obtain ⟨s,xd,_⟩ := am_total w (ad_axis w xy) d
  exact ⟨u,lin.2 hx hv xv,az_exchange w xd (aq_comm w xd (ad_axis w dv)) dv xv xy⟩

theorem multiples_linear (w : rw_marked Q e o f M D P) (hi : Turn Q e o i) (d : X) :
    LinearSet Q e o i (Divides Q e o i d) :=
  linear_push w (lattice_linear w hi) d

theorem linear_remainder (w : rw_marked Q e o f M D P) (lin : LinearSet Q e o i S)
    (ha : S a) (hb : S b) (hq : Gaussian Q e o i q) (bq : am_mul Q e o b q p)
    (pr : IntrinsicSum Q p r a) : S r := by
  obtain ⟨v,qv,_⟩ := (an_group w).inverse q
  obtain ⟨t,bv,_⟩ := am_total w (ad_axis w bq) v
  have hv := gaussian_neg w hq qv
  have st := lin.2 hv hb (aq_comm w bv (gaussian_axis w hv))
  have pt := ag_distrib w qv bq bv (am_zero_right w (ad_axis w bq))
  exact lin.1 ha st (ro_back w (an_swap w pr) pt)

/-- Pull an additive scalar-closed set back along multiplication by y. -/
theorem linear_pull (w : rw_marked Q e o f M D P) (lin : LinearSet Q e o i S)
    (ry : Aligned Q e y) :
    LinearSet Q e o i (fun a => ∃ t, am_mul Q e o y a t ∧ S t) := by
  constructor
  · rintro a b c ⟨u,ya,su⟩ ⟨v,yb,sv⟩ ab
    obtain ⟨t,yc,_⟩ := am_total w ry c
    exact ⟨t,yc,lin.1 su sv (ag_distrib w ab ya yb yc)⟩
  rintro a b c ha ⟨u,yb,su⟩ ab
  obtain ⟨v,ay,_⟩ := am_total w (ad_axis w ab) y
  obtain ⟨t,au,_⟩ := am_total w (ad_axis w ab) u
  exact ⟨t,az_exchange w ay (aq_comm w ay ry) yb ab au,lin.2 ha su au⟩

#print axioms lattice_linear
#print axioms divides_self
#print axioms divides_trans
#print axioms multiples_linear
#print axioms linear_remainder
#print axioms linear_pull
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
