import BYcInterval
import BYcCap
import BYcMean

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

/-- One clearing and one positive lower bound work over the whole
    interval. The same bound controls the magnitude at its end. -/
theorem byc_window (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hm : rc_count Q e o m) (hk : rc_count Q e o k)
    (hβ : rc_count Q e o β) (bβ : Within Q e o b β)
    (cap : Box Q e o z m)
    (dom : ∀ n x a y, rc_count Q e o n → Within Q e o β n →
      BOTotal Q e o G n x → BOTotal Q e o (BSmSize Q e o G) n a →
      am_mul Q e o z x y → Smaller Q e o a y ∨ BYbSmall Q e o G m b)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) :
    (BYbSmall Q e o G m b ∨ BXqSpike Q e o G k b) ∨
    ∃ r N l j v u, rc_count Q e o r ∧ am_mul Q e o d r N ∧ rc_count Q e o N ∧
      rc_count Q e o l ∧ BACovers Q e o N l ∧ rc_count Q e o j ∧ ¬ SameRow Q j o ∧
      BOScan Q e o (BSpSlice Q e o (BSmSize Q e o G) l) o N v ∧
      IntrinsicSum Q j j u ∧ Within Q e o v u ∧
      BYcRate Q e o G l r N e z j (BYbSmall Q e o G m b ∨ BXqSpike Q e o G k b) := by
  obtain ⟨hi,data⟩ := bo_layer w (bu_reading w hA hB mask).1 path
  have hz := bx_box_axis w cap
  obtain ⟨c,hc,upper⟩ := byc_cap w data hm hk hβ bβ cap dom
  obtain ⟨C₀,hC,mean⟩ := byc_mean w data hm hz cap hβ
    (fun n x a y hn le read cost zx => (dom n x a y hn le read cost zx).imp_right Or.inl) hc upper
  obtain ⟨s,hs,ns,family⟩ := bmd_family w hA hB mask nh (count_one w) (am_one_live w) hi
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨q,hq,cd⟩ := cd_mul w hc hd
  obtain ⟨p,Cq⟩ := plus C₀ q
  have hp := count_add w hC hq Cq
  obtain ⟨J,pJ⟩ := plus p e
  have hJ := rc_succ hp pJ
  obtain ⟨E,JJ⟩ := plus J J
  have hE := count_add w hJ hJ JJ
  obtain ⟨a₁,JE⟩ := plus J E
  obtain ⟨r,N,l,a,b₁,hr,nr,βr,dr,hl,nl,cov,full,early,kl,le⟩ :=
    byc_big w data hs ns (family i G path (bo_inside w)).1 hβ hd nd (count_add w hJ hE JE)
  have hN := count_mul w hd hr dr
  obtain ⟨v,last⟩ := byc_read w (bmag_size_data w data) hN hl cov
  obtain ⟨u,read⟩ := bo_exists w (bmag_size_data w data) (rc_null am_refl) hN
  obtain ⟨x,_,cn⟩ := cd_mul w hc hN
  rcases upper N u x hN read cn with ux|done
  case inr => exact .inl done
  obtain ⟨y,hy,Jl⟩ := cd_mul w hJ hl
  obtain ⟨η,_,El⟩ := cd_mul w hE hl
  obtain ⟨θ,_,Cl⟩ := cd_mul w hC hl
  obtain ⟨δ,_,ql⟩ := cd_mul w hq hl
  obtain ⟨ξ,aδ⟩ := plus a δ
  have tail := byc_interval w data hl hr nr hd nd dr early last read hc cn ux cd ql aδ
  have pL : Within Q e o p J := ⟨e,count_one w,pJ⟩
  have bound := fun {i t} (ip : Within Q e o i p) (il : am_mul Q e o i l t) =>
    be_mono w hl (within_trans w ip pL) (aq_comm w il (cd_axis w hl)) (aq_comm w Jl (cd_axis w hl))
  obtain ⟨j,ρ,σ,hj,nj,jj,endpt,jθ,σa⟩ := byc_reserve w hy (aq_live w Jl (roc_live w hp pJ) nl)
    (ad_right w (an_group w) JJ Jl Jl El) (ad_right w (an_group w) JE Jl El kl) le
    (bound ⟨q,hq,Cq⟩ Cl) (bound ⟨C₀,hC,an_swap w Cq⟩ ql) aδ tail
  refine .inr ⟨r,N,l,j,v,ρ,hr,dr,hN,hl,cov,hj,nj,last,jj,endpt,?_⟩
  intro t n α γ ht rt et lim scan zα
  have hn := count_mul w (count_one w) ht et
  have rn := within_trans w rt (byc_expand w (count_one w) (am_one_live w) ht et)
  have nn := fun no => read_no_back w
    (show Smaller Q e o o r from ⟨r,hr,nr,an_swap w ((rc_add_zero w am_refl).mpr am_refl)⟩)
    (within_trans w rn ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr no⟩)
  have cv : BACovers Q e o n l := fun i hi ni in' => cov i hi ni (within_trans w in' lim)
  obtain ⟨ψ,abs⟩ := byc_read w (bmag_size_data w data) hn hl cv
  obtain ⟨χ,γθ⟩ := plus γ θ
  rcases mean n l α ψ γ θ χ hn nn (within_trans w βr rn) hl cv
    (fun i j k x y hi ni le => full i j k x y hi ni (within_trans w le lim))
    scan abs zα Cl γθ with ok|done
  · exact .inl (be_skip w jθ γθ (within_trans w σa
      (within_trans w (byc_mono w data hl hr hn rn early abs) ok)))
  exact .inr done

#print axioms byc_window
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
