import ThermalCountStep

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

/-- A positive direct reading on the intervening factor rules out
    a reversed separation, even when each state is measured using
    an unrelated subdivision. -/
theorem thermal_entropy_order (w : rw_marked Q e o f M D P)
    (bd : IntrinsicSum Q B d A) (fr : am_mul Q e o F R N)
    (first : ∃ x, hs_pair Q e o true e x e x F)
    (next : ∃ x, hs_pair Q e o true e x e x R)
    (direct : EntropyBand Q e o d F x y) (px : ro_positive Q e o x)
    (hot : EntropyBand Q e o A N l u) (cold : EntropyBand Q e o B R a b) :
    ro_less Q e o a u := by
  obtain ⟨m,n,p,q,one,two,_,nq⟩ := (thermal_entropy_cut w bd fr first next).mp hot
  obtain ⟨v,nv,xv⟩ := thermal_entropy_overlap w direct one
  have pn := ro_rise w nv px (an_swap w xv)
  exact thermal_le_lt w (thermal_entropy_overlap w cold two) ⟨n,pn,an_swap w nq⟩

/-- Once a count resolves the positive increment x, take a
    sufficiently fine reading on the product and transfer it to
    the colder factor. The two states then have disjoint readings. -/
theorem thermal_entropy_apart (w : rw_marked Q e o f M D P)
    (bd : IntrinsicSum Q B d A) (fr : am_mul Q e o F R N)
    (first : ∃ x, hs_pair Q e o true e x e x F)
    (next : ∃ x, hs_pair Q e o true e x e x R)
    (direct : EntropyBand Q e o d F x y) (hx : ro_less Q e o h x)
    (cm : rc_count Q e o m) (pm : ro_positive Q e o m)
    (mh : am_mul Q e o m h v) (ev : RadialLe Q e o e v)
    (small : ∃ l u z t, EntropyBand Q e o A N l u ∧ IntrinsicSum Q l z u ∧
      am_mul Q e o m z t ∧ ro_less Q e o t e) :
    ∃ a b l u, EntropyBand Q e o B R a b ∧ EntropyBand Q e o A N l u ∧ ro_less Q e o b l := by
  obtain ⟨z,rz⟩ := next
  have rf := aq_comm w fr (am_star_axis w (ro_self w (compact_positive w rz).1))
  obtain ⟨a,b,k,t,cold,ak,mk,te⟩ :=
    thermal_cut_precision w cm (an_swap w bd) rf ⟨z,rz⟩ first small
  obtain ⟨j,nj,ej⟩ := ev
  obtain ⟨i,pi,ti⟩ := te
  obtain ⟨p,ij⟩ := (an_group w).reversible.toProbeSum.total i j
  have tv : ro_less Q e o t v :=
    ⟨p,ro_rise w nj pi (an_swap w ij),az_rotate w ti ij ej⟩
  have kx := ro_trans w ((ro_dilate w pm mk mh).mpr tv) hx
  obtain ⟨l,ax⟩ := (an_group w).reversible.toProbeSum.total a x
  obtain ⟨u,by'⟩ := (an_group w).reversible.toProbeSum.total b y
  exact ⟨a,b,l,u,cold,(thermal_entropy_cut w bd fr first ⟨z,rz⟩).mpr
    ⟨x,y,a,b,direct,cold,an_swap w ax,an_swap w by'⟩,(thermal_translate w ak ax).mp kx⟩

#print axioms thermal_entropy_order
#print axioms thermal_entropy_apart
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
