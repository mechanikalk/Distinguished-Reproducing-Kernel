import BYtDouble
import BYtSaving
import BYtCollect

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

/-- A bound on all weighted prime strides, with magnitudes taken
    before either summation. The choice of weights follows the cutoff. -/
def BYtBound (Q : X → X → Prop) (e o t d : X) (G : X → X → Prop) : Prop :=
  ∀ m, rc_count Q e o m → ∃ b, rc_count Q e o b ∧
    ∀ n, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →
      ∀ W, BOData Q e o W → BYtWeight Q e o t d W →
        ∀ z, BOScan Q e o (BLAt Q e o (BSmSize Q e o G) W n) o n z →
          BEBox Q e o m n n z

theorem byt_fold (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    ∃ t, rc_count Q e o t ∧ ¬ SameRow Q t o ∧
      (∃ k, rc_count Q e o k ∧ ¬ SameRow Q k o ∧
      ∀ a x y j u v b, rc_count Q e o a → ¬ SameRow Q a o →
        BODiv Q e o (BPgUnit Q e o t) a x → BSmSize Q e o G a y →
        IntrinsicSum Q x e j → am_mul Q e o j y u → am_mul Q e o j u v →
        am_mul Q e o k a b → Within Q e o v b) ∧
      ∀ d, rc_count Q e o d → ¬ SameRow Q d o → BYtBound Q e o t d G := by
  obtain ⟨k,t,hk,nk,ht,nt,save⟩ := byt_saving w hA hB mask nh path
  have data := bmag_size_data w (bo_layer w (bu_reading w hA hB mask).1 path).2
  have pos : ∀ a y, rc_count Q e o a → ¬ SameRow Q a o →
      BSmSize Q e o G a y → rc_count Q e o y := fun _ _ _ _ hit => hit.1
  refine ⟨t,ht,nt,⟨k,hk,nk,save⟩,?_⟩
  intro d hd nd m hm
  obtain ⟨c,hc,dk⟩ := cd_mul w hd hk
  obtain ⟨b,hb,late⟩ := byt_average w ht nt hc (aq_live w dk nd nk) hm
  refine ⟨b,hb,?_⟩
  intro n hn nn bn W coeff weight z scan
  let R := fun x y => BOScan Q e o (fun p v => BLTerm Q e o (BSmSize Q e o G) W p x v) o n y
  have row : BOData Q e o R := bk_scan_data
    (R' := fun x p v => BLTerm Q e o (BSmSize Q e o G) W p x v) w
    (fun _ => bl_cols w data coeff) (fun _ => bl_rows w data coeff) hn
  have positive : ∀ a y, rc_count Q e o a → ¬ SameRow Q a o → R a y → rc_count Q e o y := by
    intro a y _ na read
    exact bsz_div_scan (G := fun p v => BLTerm Q e o (BSmSize Q e o G) W p a v) w
      (fun _ _ hp np => byt_term_pos w pos (fun p v hp np hit => (weight p v hp np hit).1)
        na hp np) read
  obtain ⟨v,total⟩ := bo_exists w (bo_sum_data w row) (rc_null am_refl) hn
  have zv := bl_fold w data coeff hn scan total
  have limit : BEBox Q e o m n n v := by
    refine byt_double w row positive hm hn (late n hn nn bn R positive ?_) total
    intro a x y u l ha na lim freq hit xy ca
    obtain ⟨r,read⟩ := bb_supply w data coeff ha na
    have yr := bb_pad w data coeff read ha na lim hit
    have base : BBFold Q e o (BSmSize Q e o G) W a y := by
      exact bsm_end w read (am_rev yr)
    obtain ⟨q,_,ka⟩ := cd_mul w hk ha
    exact (byt_collect w ht hd hk pos weight save ha na freq base ka (bhc_assoc w dk ka ca) xy).2
  obtain ⟨a,q,l,mv,sq,nq,bound⟩ := limit
  exact ⟨a,q,l,am_move w mv am_refl (am_rev zv) am_refl,sq,nq,bound⟩

#print axioms BYtBound
#print axioms byt_fold
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
