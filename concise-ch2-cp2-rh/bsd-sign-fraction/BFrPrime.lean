import BFrFilterTail
import BFrDiffTail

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
variable {E₀ : X → Prop}

/-- In the very same layer, restore one prime on a finite prefix
    or after any earlier cutoff. The omitted case only needs the
    differences contributed by the divisor passes. -/
theorem bfr_prime (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (hp : CountPrime Q e o p) :
    BFrControl Q e o (BSpCut Q e o p G) G ∧ BFrTail Q e o (BSpCut Q e o p G) G := by
  have law := bu_reading w hA hB mask
  have data := law.1
  have dst := (bo_layer w data path).2
  have cut := bsp_cut_data w data hp
  obtain ⟨U,left,cap⟩ := bfr_cut w data hp path
  obtain ⟨V,right,late⟩ := bfr_cut_tail w data hp path
  have hu := (bo_layer w cut left).2
  have hv := (bo_layer w cut right).2
  have step : ∃ H, BOData Q e o H ∧ BORepeat Q e o (BSpCut Q e o p (BUCoeff Q e o A B h)) i H ∧
      BFrControl Q e o H G ∧ BFrTail Q e o H G := by
    obtain ⟨hh,⟨q,two,_,qh⟩,_⟩ := (bu_mask w hA hB).2 h mask
    rcases cd_decide w hp.1 hh with divides|miss
    · have base : BOAgree Q e o (BSpCut Q e o p (BUCoeff Q e o A B h)) (BUCoeff Q e o A B h) := by
        rintro n x y hn nn (⟨pn,xo⟩|⟨_,nx⟩) ny
        · exact am_trans xo (am_rev ((law.2.1 p hp).2 divides n y pn ny))
        exact data.2.2 n n x y hn nn am_refl nx ny
      have same := (bo_layers w cut data left path am_refl).mpr base
      exact ⟨U,hu,left,bfr_agree w hu dst same,bfr_tail_agree w hu dst same⟩
    have ne : ¬ SameRow Q p q := fun pq => miss (cd_move w qh (am_rev pq) am_refl)
    obtain ⟨a,pa⟩ := data.1 p hp.1 hp.2.1
    have ha := data.2.1 p a hp.1 hp.2.1 pa
    obtain ⟨box,rel⟩ := bfs_column w hA hB hh hp miss pa
    obtain ⟨H,more,fil⟩ := be_walk w data cut hp.1 hp.2.1 ha rel path
    have src := (bo_layer w cut more).2
    exact ⟨H,src,more,bfr_filter w dst src hp ne two ha box fil,
      bfr_filter_tail w dst src hp ne two ha box fil⟩
  obtain ⟨H,src,more,bound,tail⟩ := step
  have refl : BOAgree Q e o (BSpCut Q e o p (BUCoeff Q e o A B h))
      (BSpCut Q e o p (BUCoeff Q e o A B h)) :=
    fun n _ _ hn nn => cut.2.2 n n _ _ hn nn am_refl
  exact ⟨bfr_trans w cap (bfr_trans w (bfr_agree w hu src
    ((bo_layers w cut cut left more am_refl).mpr refl)) bound),
    bfr_tail_trans w late (bfr_tail_trans w (bfr_tail_agree w hv src
    ((bo_layers w cut cut right more am_refl).mpr refl)) tail)⟩

/-- Every positive power has the same coprime positions. -/
theorem bfr_power (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hp : CountPrime Q e o p) (pow : rpow_at Q e o p k d)
    (pd : CountDvd Q e o p d) :
    BOAgree Q e o (BSpRough Q e o d G) (BSpCut Q e o p G) := by
  rintro n x y hn nn (⟨no,xo⟩|⟨yes,nx⟩) (⟨pn,yo⟩|⟨miss,ny⟩)
  · exact am_trans xo (am_rev yo)
  · exact (no (fun q hq qn qd => miss
      (cd_move w qn (am_rev (bnp_power_prime w hp pow hq qd)) am_refl))).elim
  · exact (yes p hp pn pd).elim
  exact data.2.2 n n x y hn nn am_refl nx ny

#print axioms bfr_prime
#print axioms bfr_power
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
