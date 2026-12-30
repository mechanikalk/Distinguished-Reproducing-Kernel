import BYwFilter
import BYwFixed
import BYwRough2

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

/-- Read the loss on the actual layer after excluding precisely the
    prime factors of t. A single negative power of a surviving prime
    is necessary and sufficient. -/
theorem byw_support (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (tail : ∀ u, rc_count Q e o u → ¬ SameRow Q u o → BYqTail Q e o (BSpRough Q e o u G))
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) :
    (BYqBoth Q e o (BSpRough Q e o t G) ↔
      ∃ p, CountPrime Q e o p ∧ ¬ CountDvd Q e o p t ∧ BSpRed Q e o G p) ∧
    ((∃ d x, rc_count Q e o d ∧ ¬ SameRow Q d o ∧ BSpRough Q e o t G d x ∧
      Smaller Q e o x o) ↔ BYqBoth Q e o (BSpRough Q e o t G)) := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have unit := bk_unit w (bu_start am_refl am_refl) path
  have fac := bsp_factor w hA hB ((bu_mask w hA hB).2 h mask).1 path
  have rough := bsp_rough_data w data ht nt
  have bound : ∀ d, rc_count Q e o d → ¬ SameRow Q d o →
      BYqTail Q e o (BSpRough Q e o d (BSpRough Q e o t G)) := by
    intro d hd nd
    obtain ⟨u,hu,td⟩ := cd_mul w ht hd
    have nu := aq_live w td nt nd
    exact byw_agree w (bsp_rough_data w data hu nu) (bsp_rough_data w rough hd nd)
      (byw_filters w data ht hd td) (tail u hu nu)
  have test := byw_rough_loss w rough (bsp_rough_one w ht nt unit) (byw_factors w data fac t) bound
  refine ⟨?_,test⟩
  constructor
  · intro both
    obtain ⟨n,z,hn,nn,nz,neg⟩ := test.mpr both
    have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
    obtain ⟨avoid,read⟩ := nz.resolve_left (fun bad => read_no_back w neg
      ⟨z,rc_null bad.2,(zero z).1⟩)
    obtain ⟨p,k,d,b,y,block,dy,ny⟩ := bnp_power_pick w data unit fac hn nn read neg
    obtain ⟨_,_,_,_,_,pd,_⟩ := bx_block_info w block
    obtain ⟨hp,nk,pow,hb,_,db⟩ := block
    exact ⟨p,hp,avoid p hp (cd_trans w pd ⟨b,hb,db⟩),k,d,y,pow,nk,dy,ny⟩
  rintro ⟨p,hp,pt,k,d,y,pow,_,dy,neg⟩
  refine test.mp ⟨d,y,bmo_count w hp.1 pow,bmo_live w hp.2.1 pow,.inr ⟨?_,dy⟩,neg⟩
  intro q hq qd qt
  exact byq_image_avoid w hq hp.1
    (fun qp => pt (cd_move w qt (bhc_prime w hq hp qp) am_refl)) pow qd

/-- The constants and starting index may depend on the layer and t. -/
def BYwAll (Q : X → X → Prop) (e o : X) (G : X → X → Prop) : Prop :=
  ∀ t, rc_count Q e o t → ¬ SameRow Q t o → BYqBoth Q e o (BSpRough Q e o t G)

/-- The criterion on the right has no depth parameter. The
    two directions keep the very same prime for any exclusion. -/
theorem byw_all (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (test : ∀ t, rc_count Q e o t → ¬ SameRow Q t o →
      (BYqBoth Q e o (BSpRough Q e o t G) ↔
        ∃ p, CountPrime Q e o p ∧ ¬ CountDvd Q e o p t ∧ BSpRed Q e o G p)) :
    BYwAll Q e o G ↔ BXqSupply Q e o (BUCoeff Q e o A B h) := by
  have data := (bu_reading w hA hB mask).1
  constructor
  · intro all t ht nt
    obtain ⟨p,hp,pt,red⟩ := (test t ht nt).mp (all t ht nt)
    exact ⟨p,hp,pt,bsp_earlier w data (bu_start am_refl am_refl) hp path red⟩
  intro supply t ht nt
  obtain ⟨b,two⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨p,hp,pt,red⟩ := supply t ht nt
  exact (test t ht nt).mpr ⟨p,hp,pt,(byw_fixed w hA hB mask hp two path).1.mp red⟩

#print axioms byw_support
#print axioms BYwAll
#print axioms byw_all
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
