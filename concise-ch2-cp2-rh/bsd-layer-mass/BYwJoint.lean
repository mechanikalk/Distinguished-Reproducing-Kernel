import BYwFace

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
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- A negative prime square outside any given finite exclusion is
    already forced on either axis. -/
theorem byw_axis (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (axis : SameRow Q A o ∨ SameRow Q B o) :
    BXqSupply Q e o (BUCoeff Q e o A B h) := by
  intro t ht nt
  obtain ⟨r,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have hr := rc_succ (count_one w) two
  obtain ⟨p,d,hp,pt,_,_,pp,_,all⟩ :=
    bul_axis w hA hB mask nh axis two hr (bo_inside w) (bv_keep ht nt) ht nt
  obtain ⟨y,dy,neg⟩ := all o _ (bo_begin am_refl)
    ⟨r,hr,((an_group w).reversible.toProbeSum.zero (ra_origin w) r).1⟩
  exact ⟨p,hp,pt,r,d,y,rpow_succ (rpow_one w (cd_axis w hp.1)) two pp,ri_two_live w two,dy,neg⟩

theorem byw_full (w : rw_marked Q e o f M D P) (core : BYwCore Q e o)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    BYqBoth Q e o G ↔ ∃ p, CountPrime Q e o p ∧ BSpRed Q e o G p := by
  have test := (core A B h hA hB mask nh i G path).2.2.1
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have unit := bk_unit w (bu_start am_refl am_refl) path
  have fac := bsp_factor w hA hB ((bu_mask w hA hB).2 h mask).1 path
  constructor
  · intro both
    obtain ⟨n,z,hn,nn,nz,neg⟩ := test.mpr both
    obtain ⟨p,k,d,_,y,⟨hp,nk,pow,_⟩,dy,ny⟩ := bnp_power_pick w data unit fac hn nn nz neg
    exact ⟨p,hp,k,d,y,pow,nk,dy,ny⟩
  rintro ⟨p,hp,k,d,y,pow,_,dy,neg⟩
  exact test.mp ⟨d,y,bmo_count w hp.1 pow,bmo_live w hp.2.1 pow,dy,neg⟩

/-- Compare any two depths. The sign restriction is unchanged. Its
    conjunction with a face still requires an independent extension. -/
def BYwJoint (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
    ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
      (∀ a H, BORepeat Q e o (BUCoeff Q e o A B h) a H →
        (BYwAll Q e o G ↔ BYwAll Q e o H) ∧ (BYqBoth Q e o G ↔ BYqBoth Q e o H) ∧
        ∀ t, rc_count Q e o t → ¬ SameRow Q t o →
          (BYqBoth Q e o (BSpRough Q e o t G) ↔ BYqBoth Q e o (BSpRough Q e o t H))) ∧
      (SameRow Q A o ∨ SameRow Q B o → BYwAll Q e o G) ∧
      (∀ a H k, BORepeat Q e o (BUCoeff Q e o A B h) a H →
        rc_count Q e o k → BEAfter Q e o H e k → BYwAll Q e o G) ∧
      (∀ a, BOFades Q e o (BUCoeff Q e o A B h) a → BYwAll Q e o G) ∧
      ∀ q j, IntrinsicSum Q e e q → IntrinsicSum Q i e j →
        (BYwFace Q e o A B h q i j G ↔ BUIndependent Q e o A B j ∧ BYwAll Q e o G)

theorem byw_joint (w : rw_marked Q e o f M D P) (core : BYwCore Q e o) :
    BYwJoint Q e o := by
  intro A B h hA hB mask nh i G path
  have here := (core A B h hA hB mask nh i G path).2.2.2.1
  have late := fun a H k (other : BORepeat Q e o (BUCoeff Q e o A B h) a H)
      (hk : rc_count Q e o k) (bound : BEAfter Q e o H e k) =>
    here.mpr (byu_supply w (byu_core w) hA hB mask nh other hk bound)
  refine ⟨?_,fun axis => here.mpr (byw_axis w hA hB mask nh axis),late,?_,?_⟩
  · intro a H other
    have first := core A B h hA hB mask nh i G path
    have next := core A B h hA hB mask nh a H other
    obtain ⟨q,two⟩ := (an_group w).reversible.toProbeSum.total e e
    have red : ∀ p, CountPrime Q e o p → (BSpRed Q e o G p ↔ BSpRed Q e o H p) :=
      fun p hp => (first.2.2.2.2.2.2 p q hp two).1.symm.trans
        (next.2.2.2.2.2.2 p q hp two).1
    refine ⟨here.trans next.2.2.2.1.symm,?_,?_⟩
    · refine (byw_full w core hA hB mask nh path).trans
        (Iff.trans ?_ (byw_full w core hA hB mask nh other).symm)
      constructor
      · rintro ⟨p,hp,hit⟩
        exact ⟨p,hp,(red p hp).mp hit⟩
      rintro ⟨p,hp,hit⟩
      exact ⟨p,hp,(red p hp).mpr hit⟩
    intro t ht nt
    refine ((first.2.1 t ht nt).2).trans (Iff.trans ?_ (next.2.1 t ht nt).2.symm)
    constructor
    · rintro ⟨p,hp,pt,hit⟩
      exact ⟨p,hp,pt,(red p hp).mp hit⟩
    rintro ⟨p,hp,pt,hit⟩
    exact ⟨p,hp,pt,(red p hp).mpr hit⟩
  · rintro a ⟨H,other,thin⟩
    exact late a H e other (count_one w) ((be_after w).mp thin e (count_one w) (am_one_live w))
  intro q j two ij
  exact ⟨byw_extract w two path,fun both =>
    byw_face w core hA hB mask nh two path ij both.1 both.2⟩

#print axioms byw_axis
#print axioms byw_full
#print axioms BYwJoint
#print axioms byw_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
