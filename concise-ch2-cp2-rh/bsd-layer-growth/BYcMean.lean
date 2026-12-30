import BYcMeanScan
import BYcMeanCompare

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P G : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C E H J N S T U V W Y Z : X} {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}
variable {R₀ : Prop}

/-- A fixed signed advantage on the double totals forces the same
    comparison of reciprocal first scans up to a fixed multiple of
    the clearing. The cost is 2βE + (k+mk), fixed before n and l. -/
theorem byc_mean (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hm : rc_count Q e o m) (hz : Aligned Q e z) (cap : Box Q e o z m)
    (hβ : rc_count Q e o β)
    (dom : ∀ n x a y, rc_count Q e o n → Within Q e o β n →
      BOTotal Q e o G n x → BOTotal Q e o (BSmSize Q e o G) n a →
      am_mul Q e o z x y → Smaller Q e o a y ∨ R₀)
    (hk : rc_count Q e o k)
    (upper : ∀ n u v, rc_count Q e o n → BOScan Q e o (BSmSize Q e o G) o n u →
      am_mul Q e o k n v → Within Q e o u v ∨ R₀) :
    ∃ C, rc_count Q e o C ∧ ∀ n l x y u v r, rc_count Q e o n → ¬ SameRow Q n o →
      Within Q e o β n → rc_count Q e o l → BACovers Q e o n l → BCnCovers Q e o n l →
      BOScan Q e o (BSpSlice Q e o G l) o n x →
      BOScan Q e o (BSpSlice Q e o (BSmSize Q e o G) l) o n y →
      am_mul Q e o z x u → am_mul Q e o C l v → IntrinsicSum Q u v r →
      Within Q e o y r ∨ R₀ := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have mag := bmag_size_data w data
  obtain ⟨E,hE,early⟩ := byc_mean_early w data hm cap hβ
  obtain ⟨A,hA,βE⟩ := cd_mul w hβ hE
  obtain ⟨B,AA⟩ := plus A A
  have hB := count_add w hA hA AA
  obtain ⟨d,hd,mk⟩ := cd_mul w hm hk
  obtain ⟨H,kd⟩ := plus k d
  have hH := count_add w hk hd kd
  obtain ⟨C,BH⟩ := plus B H
  have hC := count_add w hB hH BH
  refine ⟨C,hC,?_⟩
  intro n l x y u v r hn nn late hl cover triple left right zx Cl uv
  obtain ⟨t,total⟩ := bo_exists w (bo_sum_data w data) (rc_null am_refl) hn
  obtain ⟨γ,full⟩ := bo_exists w (bo_sum_data w mag) (rc_null am_refl) hn
  obtain ⟨T,zt,_⟩ := am_total w hz t
  rcases dom n t γ T hn late total full zt with ⟨j,hj,_,γj⟩|done
  · obtain ⟨b,nb⟩ := plus n e
    obtain ⟨c,bc⟩ := plus b e
    have hb := rc_succ hn nb
    have hc := rc_succ hb bc
    obtain ⟨p,first⟩ := bo_exists w data (rc_null am_refl) hn
    obtain ⟨ρ,abs⟩ := bo_exists w mag (rc_null am_refl) hn
    obtain ⟨U,zp,_⟩ := am_total w hz p
    obtain ⟨κ,_,Hb⟩ := cd_mul w hH hb
    obtain ⟨θ,Uκ⟩ := plus U κ
    rcases byc_mean_first w data hm cap hk upper mk kd hn nb first abs zp Hb Uκ with bound|done
    · obtain ⟨L,hL,El⟩ := cd_mul w hE hl
      rcases byc_mean_scan w data hz hβ hE early dom hn hl triple El with
        ⟨s,α,S,i,g,q,mass,size,zs,_,_,ib,iL,Sg,small⟩|done
      · obtain ⟨δ,_,Al⟩ := cd_mul w hA hl
        obtain ⟨φ,Sδ⟩ := plus S δ
        have gδ := be_mono w hL ib (aq_comm w iL (cd_axis w hL))
          (aq_comm w (bhc_assoc w βE El Al) (cd_axis w hL))
        have lower := within_trans w small (bds_harmonic_add w (bo_inside w) gδ Sg Sδ)
        obtain ⟨η,_,Bl⟩ := cd_mul w hB hl
        obtain ⟨ω,hω,Hl⟩ := cd_mul w hH hl
        obtain ⟨W,hW,cb⟩ := cd_mul w hc hb
        obtain ⟨J,_,cl⟩ := cd_mul w hc hl
        obtain ⟨τ,_,Wω⟩ := cd_mul w hW hω
        have Jκ := aq_quad w cb (aq_comm w Hl (cd_axis w hl)) cl
          (aq_comm w Hb (cd_axis w hb)) Wω
        obtain ⟨_,_,box⟩ := ben_slice_bound w data left
        have hr := whole_add w (whole_mul w (be_integer w cap) (be_integer w box) zx)
          (.inl (count_mul w hC hl Cl)) uv
        exact .inl (byc_mean_compare w data hn nn hl cover nb bc cb cl left right
          mass size total full first abs zx zs zt zp Sδ lower ⟨j,hj,γj⟩ Uκ bound
          (ad_right w grp AA Al Al Bl) Jκ Wω (ad_right w grp BH Bl Hl Cl) uv hr)
      exact .inr done
    exact .inr done
  exact .inr done

#print axioms byc_mean
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
