import ThermalRefine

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

/-- Each count specifies a test of precision. No upper bound
    on all scalar rows by counts is used. -/
theorem thermal_precision (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (form : ∃ x, hs_pair Q e o true e x e x H) (cc : rc_count Q e o c)
    (small : ro_less Q e o H c) (cm : rc_count Q e o m) :
    ∃ l u d p, RadialBand Q e o H l u ∧ IntrinsicSum Q l d u ∧
      am_mul Q e o m d p ∧ ro_less Q e o p e := by
  obtain ⟨a,b,cell⟩ := thermal_cell_exists w form
  obtain ⟨ph,na,_,eb,_,g,_,ag,_⟩ := thermal_cell_read w cell
  obtain ⟨v,pv,hv⟩ := small
  have pc := ro_rise w ph.1 pv hv
  obtain ⟨n,cn,_⟩ := am_total w (am_star_axis w (rc_self w cc)) m
  obtain ⟨l,u,d,q,band,ld,nd,qg,_⟩ := thermal_refine w k' l' (count_mul w cc cm cn) cell ag
  obtain ⟨p,md,_⟩ := am_total w (am_star_axis w (rc_self w cm)) d
  have qb := thermal_le_trans w qg ⟨a,na,an_swap w ag⟩
  have qc := thermal_le_lt w qb (ro_trans w (roc_next w (an_swap w eb)) ⟨v,pv,hv⟩)
  exact ⟨l,u,d,p,band,ld,md,
    (ro_dilate w pc (thermal_reassociate w cn md nd) (am_one_right w (ad_axis w cn))).mpr qc⟩

/-- Adding the same measured excess to the two readings gives
    the proposed normalized entropy intervals. -/
def EntropyBand (Q : X → X → Prop) (e o A N l u : X) : Prop :=
  ∃ x y, RadialBand Q e o N x y ∧ IntrinsicSum Q A x l ∧ IntrinsicSum Q A y u

theorem thermal_entropy_overlap (w : rw_marked Q e o f M D P)
    (first : EntropyBand Q e o A N l u) (next : EntropyBand Q e o A N a b) :
    RadialLe Q e o l b := by
  obtain ⟨_,_,one,ax,_⟩ := first
  obtain ⟨_,_,two,_,ay⟩ := next
  exact thermal_le_add w (thermal_le_same w am_refl) (thermal_band_overlap w one two) ax ay

theorem thermal_entropy_precision (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (form : ∃ x, hs_pair Q e o true e x e x N) (cc : rc_count Q e o c)
    (small : ro_less Q e o N c) (cm : rc_count Q e o m) (A : X) :
    ∃ l u d p, EntropyBand Q e o A N l u ∧ IntrinsicSum Q l d u ∧
      am_mul Q e o m d p ∧ ro_less Q e o p e := by
  obtain ⟨x,y,d,p,band,xd,md,pe⟩ := thermal_precision w k' l' form cc small cm
  obtain ⟨l,ax⟩ := (an_group w).reversible.toProbeSum.total A x
  obtain ⟨u,ay⟩ := (an_group w).reversible.toProbeSum.total A y
  exact ⟨l,u,d,p,⟨x,y,band,ax,ay⟩,thermal_regroup w ax xd ay,md,pe⟩

#print axioms thermal_precision
#print axioms EntropyBand
#print axioms thermal_entropy_overlap
#print axioms thermal_entropy_precision
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
