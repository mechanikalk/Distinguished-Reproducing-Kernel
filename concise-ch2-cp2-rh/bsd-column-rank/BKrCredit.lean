import BKrPay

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

variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

theorem bkr_credit (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hr : CountPrime Q e o r) (cut : CountDvd Q e o r h)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (ha : rc_count Q e o a) (as' : IntrinsicSum Q a e s)
    (good : BKrGood Q e o h G j a s t) (hl : rc_count Q e o l) :
    BOData Q e o (BKrCredit Q e o A B G r t l) ∧
      ∀ d u, rc_count Q e o d → ¬ SameRow Q d o → BKrCredit Q e o A B G r t l d u →
        rc_count Q e o u := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have total : ∀ d, rc_count Q e o d → ¬ SameRow Q d o →
      ∃ u, BKrCredit Q e o A B G r t l d u ∧ rc_count Q e o u := by
    intro d hd nd
    rcases bnp_power_cases w hd nd with ⟨p,k,hp,pd,nk⟩|no
    · rcases bsp_avoid_cases w ht nt hd with keep|miss
      · have div := (multiplicity_support w hp ((multiplicity_power w hp pd p).1 am_refl)).mpr nk
        obtain ⟨N,Np,hN,_⟩ := bu_count w hA hB hp
        obtain ⟨y,dy⟩ := data.1 d hd nd
        obtain ⟨b,rb,hb⟩ := bmo_pow w hr.1 (rpow_count pd)
        obtain ⟨v,bv⟩ := (bo_repeat_data w data).1 b hb (bmo_live w hr.2.1 rb)
        rcases cd_decide w hN hl with Nl|miss
        · have hv := bkr_omit w hA hB mask path hr cut rb bv
          have save := (good p hp (keep p hp div)).2.2 k d y
          obtain ⟨u,pay,hu⟩ := bkr_pay w ha as' hd (data.2.1 d y hd nd dy) hv
            (fun _ _ => save _ _ pd nk dy) hl Nl
          exact ⟨u,.inr ⟨keep,p,k,y,b,v,N,hp,pd,nk,dy,rb,bv,Np,.inr ⟨Nl,pay⟩⟩,hu⟩
        exact ⟨o,.inr ⟨keep,p,k,y,b,v,N,hp,pd,nk,dy,rb,bv,Np,.inl ⟨miss,am_refl⟩⟩,rc_null am_refl⟩
      exact ⟨o,.inl ⟨.inr miss,am_refl⟩,rc_null am_refl⟩
    exact ⟨o,.inl ⟨.inl no,am_refl⟩,rc_null am_refl⟩
  have count : ∀ d u, rc_count Q e o d → ¬ SameRow Q d o →
      BKrCredit Q e o A B G r t l d u → rc_count Q e o u := by
    intro d u hd nd read
    obtain ⟨v,other,hv⟩ := total d hd nd
    exact count_move w hv (bkr_same w hA hB data hr hd nd am_refl other read)
  refine ⟨⟨?_,fun _ _ hd nd read => .inl (count _ _ hd nd read),
    fun _ _ _ _ hd nd dn => bkr_same w hA hB data hr hd nd dn⟩,count⟩
  intro d hd nd
  obtain ⟨u,read,_⟩ := total d hd nd
  exact ⟨u,read⟩

theorem bkr_read (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hr : CountPrime Q e o r) (cut : CountDvd Q e o r h)
    (ha : rc_count Q e o a) (as' : IntrinsicSum Q a e s)
    (good : BKrGood Q e o h G j a s t) (hl : rc_count Q e o l)
    (hp : CountPrime Q e o p) (pd : rpow_at Q e o p k d) (nk : ¬ SameRow Q k o)
    (dy : G d y) (rb : rpow_at Q e o r k b) (bv : BODiv Q e o G b v)
    (Np : BUCount Q e o A B p N) (Nl : CountDvd Q e o N l)
    (keep : BSpAvoid Q e o t d) (read : BKrCredit Q e o A B G r t l d u) :
    BKrPay Q e o l N d y v u := by
  have hd := bmo_count w hp.1 pd
  have nd := bmo_live w hp.2.1 pd
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have div := (multiplicity_support w hp ((multiplicity_power w hp pd p).1 am_refl)).mpr nk
  have hv := bkr_omit w hA hB mask path hr cut rb bv
  have save := (good p hp (keep p hp div)).2.2 k d y
  obtain ⟨z,pay,_⟩ := bkr_pay w ha as' hd (data.2.1 d y hd nd dy) hv
    (fun _ _ => save _ _ pd nk dy) hl Nl
  have zu := bkr_same w hA hB data hr hd nd am_refl
    (.inr ⟨keep,p,k,y,b,v,N,hp,pd,nk,dy,rb,bv,Np,.inr ⟨Nl,pay⟩⟩) read
  obtain ⟨i,c,t',dy',iv,lc,Nz⟩ := pay
  exact ⟨i,c,t',dy',iv,lc,am_move w Nz am_refl zu am_refl⟩

#print axioms bkr_credit
#print axioms bkr_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
