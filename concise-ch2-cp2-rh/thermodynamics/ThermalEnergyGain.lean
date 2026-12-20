import ThermalEnergyThreshold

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

/-- For each positive scalar gain g the observed energy can be made
    smaller than its reciprocal exactly when some count exceeds g. -/
theorem thermal_energy_gain (w : rw_marked Q e o f M D P)
    (existsAt : ∀ i, rc_count Q e o i → ¬ SameRow Q i o → ∃ C, ContactEnergyAt Q e o K L r s k i C)
    (data : ∀ i C, ContactEnergyAt Q e o K L r s k i C →
      rc_count Q e o i ∧ (¬ SameRow Q i o) ∧ ro_positive Q e o C ∧
      ∃ m p d, rc_count Q e o m ∧ RadialLe Q e o i m ∧ am_mul Q e o m p e ∧
        ro_less Q e o C p ∧ IntrinsicSum Q C C d ∧ ro_less Q e o p d)
    (pg : ro_positive Q e o g) :
    let energy := ContactEnergyAt Q e o K L r s k
    let covered := ∃ n, rc_count Q e o n ∧ ro_less Q e o g n
    (covered ↔ ∃ i C y, energy i C ∧ am_mul Q e o g C y ∧ ro_less Q e o y e) ∧
    (covered ↔ ∃ n, rc_count Q e o n ∧ (¬ SameRow Q n o) ∧
      ∀ i, rc_count Q e o i → RadialLe Q e o n i →
        ∀ C, energy i C → ∃ y, am_mul Q e o g C y ∧ ro_less Q e o y e) := by
  intro energy covered
  obtain ⟨q,pq,gq,_⟩ := thermal_divide w pg (ro_unit w)
  have read : ∀ C, ro_less Q e o C q ↔ ∃ y, am_mul Q e o g C y ∧ ro_less Q e o y e := by
    intro C
    constructor
    · intro cq
      obtain ⟨y,gc,_⟩ := am_total w (ad_axis w gq) C
      exact ⟨y,gc,(ro_dilate w pg gc gq).mp cq⟩
    rintro ⟨_,gc,ye⟩
    exact (ro_dilate w pg gc gq).mpr ye
  have counts : covered ↔ ∃ n b, rc_count Q e o n ∧ am_mul Q e o n q b ∧ ro_less Q e o e b := by
    constructor
    · rintro ⟨n,cn,gn⟩
      obtain ⟨b,qn,_⟩ := am_total w (ad_axis w (am_reverse w gq)) n
      exact ⟨n,b,cn,aq_comm w qn (am_star_axis w (rc_self w cn)),
        (ro_dilate w pq (am_reverse w gq) qn).mp gn⟩
    rintro ⟨n,b,cn,nq,eb⟩
    exact ⟨n,cn,(ro_dilate w pq (am_reverse w gq)
      (aq_comm w nq (ad_axis w (am_reverse w gq)))).mpr eb⟩
  obtain ⟨one,later⟩ := thermal_energy_threshold w existsAt data pq.1
  refine ⟨(counts.trans one).trans ?_,(counts.trans later).trans ?_⟩
  · constructor
    · rintro ⟨i,C,obs,cq⟩
      obtain ⟨y,gc,ye⟩ := (read C).mp cq
      exact ⟨i,C,y,obs,gc,ye⟩
    rintro ⟨i,C,y,obs,gc,ye⟩
    exact ⟨i,C,obs,(read C).mpr ⟨y,gc,ye⟩⟩
  constructor
  · rintro ⟨n,cn,nz,all⟩
    exact ⟨n,cn,nz,fun i ci ni C obs => (read C).mp (all i ci ni C obs)⟩
  rintro ⟨n,cn,nz,all⟩
  exact ⟨n,cn,nz,fun i ci ni C obs => (read C).mpr (all i ci ni C obs)⟩

#print axioms thermal_energy_gain
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
