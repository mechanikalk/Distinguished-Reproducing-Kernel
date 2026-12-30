import BYdUniform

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

/-- One exclusion, made before choosing any marks or precision,
    suffices for both the fixed and moving comparisons. -/
theorem byd_both (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) :
    ∃ s, rc_count Q e o s ∧ ¬ SameRow Q s o ∧
      (BOFades Q e o (BUCoeff Q e o A B h) i ↔ BYdAll Q e o A B i G s) ∧
      ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p s →
        ¬ CountDvd Q e o p t ∧ ¬ CountDvd Q e o p h ∧
        ∀ F c r, BARead Q e o A B p F c r →
          (BOFades Q e o (BUCoeff Q e o A B h) i ↔ BYdSmall Q e o A B p i F G) := by
  have src := (bu_reading w hA hB mask).1
  obtain ⟨hi,data⟩ := bo_layer w src path
  have fade := bo_replace w src src (fun a _ _ ha na => src.2.2 a a _ _ ha na am_refl) path am_refl
  obtain ⟨hh,⟨j,two,_,jh⟩,_⟩ := (bu_mask w hA hB).2 h mask
  obtain ⟨s,hs,ns,all⟩ := bv_join w (bv_keep ht nt)
    (bv_join w (bv_keep hh nh) (byd_bound w hA hB mask nh hi))
  have law : ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p s →
      ∀ F c r, BARead Q e o A B p F c r →
        (BOFades Q e o (BUCoeff Q e o A B h) i ↔ BYdSmall Q e o A B p i F G) := by
    intro p hp ps F c r read
    obtain ⟨_,keep,safe⟩ := all p hp ps
    have odd : ¬ SameRow Q p j := fun pj => keep (cd_move w jh (am_rev pj) am_refl)
    obtain ⟨d,ci⟩ := (an_group w).reversible.toProbeSum.total c i
    obtain ⟨a,da⟩ := (an_group w).reversible.onto d p
    exact fade.trans (byd_fixed w data hp two odd read ci da (safe F c r d a read ci da))
  refine ⟨s,hs,ns,⟨fun small => byd_uniform w data (fun p hp ps => (all p hp ps).2.2)
    (fade.mp small),?_⟩,fun p hp ps => ⟨(all p hp ps).1,(all p hp ps).2.1,law p hp ps⟩⟩
  intro small
  obtain ⟨p,_,hp,_,ps⟩ := bv_witness w (bv_keep hs ns)
  obtain ⟨_,grid,_,_⟩ := bu_count w hA hB hp
  obtain ⟨m,c,r,pp,scan,_⟩ := bv_first grid
  exact (law p hp ps (fun _ _ => False) c r ⟨m,pp,scan⟩).mpr (byd_one w small hp ps)

#print axioms byd_both
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
