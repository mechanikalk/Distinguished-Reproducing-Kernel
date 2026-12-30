import BYlRange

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

/-- Take s = a r. At sufficiently late endpoints the primes through s
    fit a times inside r, and those through n fit a times inside s. -/
theorem bym_range (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o) :
    ∃ b, rc_count Q e o b ∧ ∀ n r, rc_count Q e o n → Within Q e o b n →
      BYlCut Q e o n r →
      ∃ s l u d g, rc_count Q e o s ∧ ¬ SameRow Q s o ∧
        Within Q e o r s ∧ Within Q e o s n ∧
        BOScan Q e o (BFsKeep Q o (CountPrime Q e o) (BAOnes Q e)) o s u ∧
        am_mul Q e o a u d ∧ Within Q e o d r ∧
        BOScan Q e o (BFsKeep Q o (CountPrime Q e o) (BAOnes Q e)) o n l ∧
        am_mul Q e o a l g ∧ Within Q e o g s := by
  obtain ⟨k,hk,aa⟩ := cd_mul w ha ha
  obtain ⟨c,hc,save⟩ := byj_sparse w hk
  obtain ⟨j,hj,grow⟩ := byl_range w hc
  obtain ⟨m,hm,fit⟩ := byl_range w ha
  obtain ⟨b,hb,late⟩ := bb_middle_after w hj hm
  refine ⟨b,hb,?_⟩
  intro n r hn bn cut
  obtain ⟨jn,mn,_⟩ := late n bn
  obtain ⟨hr,nr,_,l,p,t,_,_,scan,two,pp,v,tl,vr⟩ := byl_cut w hn cut
  obtain ⟨s,hs,ar⟩ := cd_mul w ha hr
  obtain ⟨x,_,cr⟩ := cd_mul w hc hr
  have rs := be_mono w hr (be_pos w ha na) (am_one_right w (cd_axis w hr))
    (aq_comm w ar (cd_axis w hr))
  have cs := within_trans w (grow n r x hn jn cut cr).1 rs
  have sn := (fit n r s hn mn cut ar).2
  have counts : ∀ i j, rc_count Q e o i → ¬ SameRow Q i o →
      BFsKeep Q o (CountPrime Q e o) (BAOnes Q e) i j → rc_count Q e o j := by
    rintro _ _ _ _ (⟨_,eq⟩|⟨_,eq⟩)
    · exact count_move w (count_one w) (am_rev eq)
    exact rc_null eq
  obtain ⟨u,read⟩ := bo_exists w (bfs_keep w (ba_ones w) (bpg_prime w)) (rc_null am_refl) hs
  have hu := bsz_div_scan w counts read
  obtain ⟨d,hd,au⟩ := cd_mul w ha hu
  obtain ⟨y,_,ku⟩ := cd_mul w hk hu
  have dr := be_order w ha na hd hr (bhc_assoc w aa au ku) ar (save s u y hs cs read ku)
  have hl := bsz_div_scan w counts scan
  obtain ⟨g,_,al⟩ := cd_mul w ha hl
  have hp := rc_succ (count_one w) two
  have np := ri_two_live w two
  have et := be_pos w (count_mul w hp hp pp) (aq_live w pp np np)
  have lv := be_mono w hl et (am_one_right w (cd_axis w hl)) (aq_comm w tl (cd_axis w hl))
  exact ⟨s,l,u,d,g,hs,aq_live w ar na nr,rs,sn,read,au,dr,scan,al,
    be_mono w ha (within_trans w lv vr) al ar⟩

#print axioms bym_range
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
