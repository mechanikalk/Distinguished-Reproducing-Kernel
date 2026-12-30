import BCdSame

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

theorem bcd_credit (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (data : BOData Q e o G)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hg : rc_count Q e o g) (good : BCdGood Q e o A B h G t g)
    (hl : rc_count Q e o l) (lg : am_mul Q e o l g k) :
    BOData Q e o (BCdCredit Q e o A B G t l k) ∧
      ∀ d u, rc_count Q e o d → ¬ SameRow Q d o → BCdCredit Q e o A B G t l k d u →
        rc_count Q e o u := by
  have total : ∀ d, rc_count Q e o d → ¬ SameRow Q d o →
      ∃ u, BCdCredit Q e o A B G t l k d u ∧ rc_count Q e o u := by
    intro d hd nd
    rcases bnp_power_cases w hd nd with ⟨p,j,hp,pow,nj⟩|no
    · rcases bsp_avoid_cases w ht nt hd with keep|miss
      · obtain ⟨i,a,pa,_,pd⟩ := (rpow_cases pow).resolve_left (fun h => nj h.1)
        have ha := bmo_count w hp.1 pa
        obtain ⟨N,Np,hN,_⟩ := bu_count w hA hB hp
        obtain ⟨y,dy⟩ := data.1 d hd nd
        rcases cd_decide w hN hl with Nl|miss
        · obtain ⟨s,u,v,ys,hs,Na,gs,uv⟩ :=
            ((good p hp (keep p hp ⟨a,ha,pd⟩)).2 N Np).2.2 i a d y pa pd dy
          obtain ⟨z,pay,hz⟩ := bcd_pay w ha hg hl lg Nl ys hs Na gs uv
          exact ⟨z,.inr ⟨keep,p,i,a,y,N,hp,pa,pd,dy,Np,.inr ⟨Nl,pay⟩⟩,hz⟩
        exact ⟨o,.inr ⟨keep,p,i,a,y,N,hp,pa,pd,dy,Np,.inl ⟨miss,am_refl⟩⟩,rc_null am_refl⟩
      exact ⟨o,.inl ⟨.inr miss,am_refl⟩,rc_null am_refl⟩
    exact ⟨o,.inl ⟨.inl no,am_refl⟩,rc_null am_refl⟩
  have count : ∀ d u, rc_count Q e o d → ¬ SameRow Q d o →
      BCdCredit Q e o A B G t l k d u → rc_count Q e o u := by
    intro d u hd nd read
    obtain ⟨v,other,hv⟩ := total d hd nd
    exact count_move w hv (bcd_same w hA hB data good hd nd am_refl other read)
  refine ⟨⟨?_,fun _ _ hd nd read => .inl (count _ _ hd nd read),
    fun _ _ _ _ hd nd dn => bcd_same w hA hB data good hd nd dn⟩,count⟩
  intro d hd nd
  obtain ⟨u,read,_⟩ := total d hd nd
  exact ⟨u,read⟩

theorem bcd_read (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (data : BOData Q e o G)
    (hg : rc_count Q e o g) (good : BCdGood Q e o A B h G t g)
    (hl : rc_count Q e o l) (lg : am_mul Q e o l g k)
    (hp : CountPrime Q e o p) (pa : rpow_at Q e o p i a) (pd : am_mul Q e o p a d)
    (dy : G d y) (Np : BUCount Q e o A B p N) (Nl : CountDvd Q e o N l)
    (keep : BSpAvoid Q e o t d) (read : BCdCredit Q e o A B G t l k d u) :
    BCdPay Q e o l k N a d y u := by
  have ha := bmo_count w hp.1 pa
  obtain ⟨_,_,saving⟩ := (good p hp (keep p hp ⟨a,ha,pd⟩)).2 N Np
  obtain ⟨s,b,c,ys,hs,Na,gs,bc⟩ := saving i a d y pa pd dy
  obtain ⟨v,pay,_⟩ := bcd_pay w ha hg hl lg Nl ys hs Na gs bc
  have vu := bcd_same w hA hB data good (count_mul w hp.1 ha pd)
    (aq_live w pd hp.2.1 (bmo_live w hp.2.1 pa)) am_refl
    (.inr ⟨keep,p,i,a,y,N,hp,pa,pd,dy,Np,.inr ⟨Nl,pay⟩⟩) read
  obtain ⟨s,α,γ,η,ys,la,va,Nγ,ks⟩ := pay
  exact ⟨s,α,γ,η,ys,la,(ag_rows w vu am_refl am_refl).mp va,Nγ,ks⟩

#print axioms bcd_credit
#print axioms bcd_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
