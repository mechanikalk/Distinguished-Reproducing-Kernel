import ThermalMassOrder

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

/-- If x=1+mu for recovered counts, then x squared also has
    the form 1+mv. The new coefficient is u(1+x). -/
theorem thermal_count_square_step (w : rw_marked Q e o f M D P)
    (cm : rc_count Q e o m) (cu : rc_count Q e o u)
    (mu : am_mul Q e o m u a) (ea : IntrinsicSum Q e a x)
    (xx : am_mul Q e o x x y) :
    ∃ v b, rc_count Q e o v ∧ am_mul Q e o m v b ∧ IntrinsicSum Q e b y := by
  have cx := count_add w (count_one w) (count_mul w cm cu mu) ea
  obtain ⟨g,xe⟩ := (an_group w).reversible.toProbeSum.total x e
  obtain ⟨v,ug,_⟩ := am_total w (am_star_axis w (rc_self w cu)) g
  obtain ⟨b,mv,_⟩ := am_total w (ad_axis w mu) v
  have ra := am_closed w mu (ad_axis w ug)
  obtain ⟨k,ax,_⟩ := am_total w ra x
  have xa := ad_right w (an_group w) ea am_one_left ax xx
  obtain ⟨t,ag,_⟩ := am_total w ra g
  have ag' := am_move w ag am_refl am_refl (am_assoc w mu ug ag mv)
  have ak := ag_distrib w (an_swap w xe) (am_one_right w ra) ax ag'
  exact ⟨v,b,count_mul w cu (rc_succ cx xe) ug,mv,az_rotate w ea ak xa⟩

/-- A positive difference between two recovered multiples of m
    is itself a positive recovered multiple of m. -/
theorem thermal_count_multiple (w : rw_marked Q e o f M D P)
    (pm : ro_positive Q e o m) (pd : ro_positive Q e o d)
    (ca : rc_count Q e o a) (cb : rc_count Q e o b)
    (ma : am_mul Q e o m a x) (mb : am_mul Q e o m b y)
    (xd : IntrinsicSum Q x d y) :
    ∃ v, rc_count Q e o v ∧ ¬ SameRow Q v o ∧ am_mul Q e o m v d := by
  have ab := (ro_dilate w pm ma mb).mpr ⟨d,pd,xd⟩
  obtain ⟨v,cv,nv,av⟩ := (roc_gap w ca cb).mp ab
  obtain ⟨u,mv,_⟩ := am_total w (ad_axis w ma) v
  exact ⟨v,cv,nv,am_move w mv am_refl am_refl
    ((an_group w).cancel (ag_distrib w av ma mv mb) xd am_refl)⟩

/-- No recovered count lies strictly between zero and the unit. -/
theorem thermal_subunit_noncount (w : rw_marked Q e o f M D P)
    (pz : ro_positive Q e o Z) (ze : ro_less Q e o Z e) : ¬ rc_count Q e o Z := by
  intro cz
  obtain ⟨i,ci,ei⟩ := thermal_count_before w cz pz
  exact ro_strict w (thermal_le_lt w ⟨i,roc_nonnegative w ci,ei⟩ ze) am_refl

#print axioms thermal_count_square_step
#print axioms thermal_count_multiple
#print axioms thermal_subunit_noncount
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
