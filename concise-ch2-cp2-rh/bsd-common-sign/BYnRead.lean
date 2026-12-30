import BYnSide
import BMvRead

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

/-- Read the marked expression on the very same row as the complement
    of the single-prime intersection. No new choice of coefficient. -/
theorem byn_read (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (steps : BPySteps Q e o A B h p i C F G)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (read : BMvRead Q e o A B p i F G n y) :
    ∃ I x, BORepeat Q e o (BFsKeep Q o (fun v => ¬ CountDvd Q e o p v)
      (BUCoeff Q e o A B h)) i I ∧ BOTotal Q e o I n x ∧ SameRow Q x y := by
  have hh := ((bu_mask w hA hB).2 h mask).1
  have src := (bu_reading w hA hB mask).1
  have hi := (bo_layer w src (bpy_chain w hA hB mask nh steps).2).1
  obtain ⟨g,hg,ph⟩ := cd_mul w hp.1 hh
  have law := bu_law w hA hB hg
  obtain ⟨H,right⟩ := bo_supply (F:=BUCoeff Q e o A B g) hi
  have obs := (bmv_read w hA hB mask nh hp keep steps ph right hn nn).mp read
  obtain ⟨I,left⟩ := bo_supply (F:=BFsKeep Q o (fun v => ¬ CountDvd Q e o p v)
    (BUCoeff Q e o A B h)) hi
  have data := bfs_keep w src (bfs_neg (bic_test w hp.1))
  have out := bu_data w law
  have cut := (bo_layer w data left).2
  obtain ⟨x,xt⟩ := (bo_sum_data w (bo_sum_data w cut)).1 n hn nn
  refine ⟨I,x,left,xt,?_⟩
  refine (bo_total_iff w cut (bo_layer w out right).2).mpr
    ((bo_layers w data out left right am_refl).mpr ?_) n x y hn nn xt obs
  rintro m u v hm _ (⟨miss,mu⟩|⟨hit,uo⟩) mv
  · exact bu_unique w law (be_keep w hA hB hh hp ph miss mu) mv
  exact am_trans uo (am_rev (bu_omit w law hp ⟨h,hh,ph⟩
    ((cd_decide w hp.1 hm).resolve_right hit) mv))

#print axioms byn_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
