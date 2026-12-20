import ThermalFactor

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Multiply both readings by one more factor. The new first
    increment is d+xA and the new half second difference is N+x l.
    Here l=B-A. Only the original multiplication equations enter. -/
theorem thermal_factor_step (w : rw_marked Q e o f M D P)
    (old : FactorDifferences Q e A B d N l)
    (step : ShellFactor Q e o x u v) (ua : am_mul Q e o u A C)
    (vb : am_mul Q e o v B E) :
    ∃ p q h m k, am_mul Q e o x A p ∧ am_mul Q e o x l q ∧
      IntrinsicSum Q d p h ∧ IntrinsicSum Q N q m ∧ FactorDifferences Q e C E h m k := by
  obtain ⟨ed,al,t,nn,dt⟩ := old
  obtain ⟨hx,ex,ux⟩ := step
  have rx := (thermal_factor_axis w hx).2
  have g := an_group w
  have add := g.reversible.toProbeSum.total
  obtain ⟨p,xp,_⟩ := am_total w rx A
  obtain ⟨q,xq,_⟩ := am_total w rx l
  obtain ⟨b,xb,_⟩ := am_total w rx B
  obtain ⟨z,ub,_⟩ := am_total w (ad_axis w ua) B
  have ap := ad_right w g ex am_one_left xp ua
  have bz := ad_right w g ex am_one_left xb ub
  have be := ad_right w g ux ub xb vb
  have pq := ag_distrib w al xp xq xb
  obtain ⟨h,dp⟩ := add d p
  obtain ⟨m,nq⟩ := add N q
  obtain ⟨j,qq⟩ := add q q
  obtain ⟨i,pj⟩ := add p j
  obtain ⟨a,tj⟩ := add t j
  obtain ⟨k,li⟩ := add l i
  obtain ⟨s,bb⟩ := add b b
  have mm := raq_medial w nn qq nq nq tj
  have ha := raq_medial w dt pj dp tj li
  have pi := az_rotate w pq (an_swap w (thermal_regroup w pq qq pj)) bb
  have ck := raq_medial w al pi ap li (az_rotate w bz bb be)
  exact ⟨p,q,h,m,k,xp,xq,dp,nq,az_rotate w ed dp ap,ck,a,mm,ha⟩

#print axioms thermal_factor_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
