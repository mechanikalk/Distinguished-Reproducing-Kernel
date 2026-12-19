import HQTrial

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d g h i j k m n p q r u v x y z : X}

variable {K L : X → X → X → Prop}

variable {α : Type} {I : α → Prop}
variable {F : (α → X → Prop) → X → Prop}
variable {A : X → X → (α → X) → (α → X) → Prop}
variable {B : X → X → (α → X) → (α → X) → Prop}
variable {R : X → X → X → X → Prop} {φ ψ ρ σ : α → X}
variable {ι : α} {ξ η μ : X}
variable {C E : X → X → X → Prop}
variable {T S : X → X → (X → X → X → Prop) → Prop}
variable {W : X → X → X → (X → X → X → Prop) → Prop}

/-- Test the two slots independently at the same unit. Add the
    corresponding outgoing readings before clearing the endpoint. -/
def HQUnits (Q : X → X → Prop) (e o : X) (R : X → X → X → X → Prop) (q c : X) : Prop :=
  ∃ y j x k t, R e o y j ∧ R o e x k ∧ IntrinsicSum Q y k t ∧ am_mul Q e o q t c

/-- Every choice of the two trials gives the diagonal comparison. -/
theorem hq_units (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (path : WeakString Q e o K L i d q T) (fit : HKFit Q e o K L d I F A T)
    (rep : RepresentsForm Q e o q u a v g T)
    (first : HQTrial Q e o K L d I F A e o y j)
    (second : HQTrial Q e o K L d I F A o e x k)
    (sum : IntrinsicSum Q y k t) :
    am_mul Q e o q t c ↔ Diagonal Q u v g c := by
  have grp := an_group w
  have rq := gaussian_axis w (string_mark w hi path).1
  obtain ⟨_,_,ry,rj,C,one,read⟩ := (hq_trial fit).mp first
  obtain ⟨_,_,rx,rk,E,two,next⟩ := (hq_trial fit).mp second
  obtain ⟨b,eb,_⟩ := grp.inverse e
  obtain ⟨Y,qy,_⟩ := am_total w rq y
  obtain ⟨J,qj,_⟩ := am_total w rq j
  obtain ⟨X₁,qx,_⟩ := am_total w rq x
  obtain ⟨K₁,qk,_⟩ := am_total w rq k
  obtain ⟨⟨s,r,es,bv,sr⟩,_⟩ :=
    rep e b o y j Y J C am_unit (az_diff_axis w am_unit (am_null w) eb) eb ry rj one read qy qj
  have neg := ad_right w grp eb am_one_left bv am_zero_left
  have yv := (ag_rows w am_refl am_refl (am_congr w es am_one_left am_refl am_refl)).mp
    (ro_back w sr (an_swap w neg))
  have eg := (weak_second w rep am_unit rx rk two next qx qk).2
  have qg := am_move w qk am_refl am_refl (am_congr w eg am_one_left am_refl am_refl)
  constructor
  · intro qt
    obtain ⟨p,gp⟩ := grp.reversible.onto g v
    exact ⟨p,an_swap w gp,defect_assoc w (ag_distrib w sum qy qg qt) gp yv⟩
  rintro ⟨p,pg,cp⟩
  obtain ⟨z,qt,_⟩ := am_total w rq t
  have zp := defect_assoc w (ag_distrib w sum qy qg qt) (an_swap w pg) yv
  exact am_move w qt am_refl am_refl (grp.cancel (an_swap w zp) (an_swap w cp) am_refl)

/-- The two experiments are realizable on the very same graph. -/
theorem hq_pair (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (dd : am_mul Q e o d d z) (path : WeakString Q e o K L i d q T)
    (fit : HKFit Q e o K L d I F A T)
    (rep : RepresentsForm Q e o q u a v g T) :
    HQUnits Q e o (HQTrial Q e o K L d I F A) q c ↔ Diagonal Q u v g c := by
  constructor
  · rintro ⟨y,j,x,k,t,one,two,sum,qt⟩
    exact (hq_units w hi path fit rep one two sum).mp qt
  intro diag
  obtain ⟨y,j,one⟩ := hq_realize w hi k' l' dd path fit am_unit (am_null w)
  obtain ⟨x,k,two⟩ := hq_realize w hi k' l' dd path fit (am_null w) am_unit
  obtain ⟨t,sum⟩ := (an_group w).reversible.toProbeSum.total y k
  exact ⟨y,j,x,k,t,one,two,sum,(hq_units w hi path fit rep one two sum).mpr diag⟩

#print axioms HQUnits
#print axioms hq_units
#print axioms hq_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
