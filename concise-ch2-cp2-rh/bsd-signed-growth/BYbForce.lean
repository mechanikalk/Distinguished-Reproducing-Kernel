import BYbPeriod
import BYbChoose
import BYbRound
import BYbSignWindow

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

/-- Transfer an estimate on the aligned restricted totals back to
    the absolute total at n. The only loss is the factor four for
    rounding n+1 down to a multiple of d. -/
theorem byb_force (w : rw_marked Q e o f M D P) {R₀ : Prop}
    (src : BOData Q e o F) (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (hJ : rc_count Q e o J) (nJ : ¬ SameRow Q J o) (Jb : IntrinsicSum Q J e b)
    (db : am_mul Q e o d b s) (hn : rc_count Q e o n)
    (sn : Within Q e o s n) (nv : IntrinsicSum Q n e v)
    (hz : Aligned Q e z) (cap : Box Q e o z m) (hm : rc_count Q e o m)
    (hk : rc_count Q e o k) (hl : rc_count Q e o l)
    (two : IntrinsicSum Q e e p) (four : am_mul Q e o p p q)
    (ql : am_mul Q e o q l a) (at' : am_mul Q e o a t c) (cg : Within Q e o c g)
    (tz : am_mul Q e o t z u) (gk : am_mul Q e o g k h)
    (rate : BYbRate Q e o (BSpRough Q e o t F) d u h b n R₀)
    (read : BOTotal Q e o (BSmSize Q e o F) n x)
    (vv : am_mul Q e o v v A) (kA : am_mul Q e o k A B)
    (lB : am_mul Q e o l B E) (mx : am_mul Q e o m x N) :
    Within Q e o E N ∨ R₀ := by
  have hb := rc_succ hJ Jb
  obtain ⟨j,r,i,y,hj,bj,dj,hi,ir,rn,rr,vy⟩ := byb_round w hd nd hb (roc_live w hJ Jb) db hn sn nv
  have jr := be_mono w hj (be_pos w hd nd) (am_one_right w (cd_axis w hj))
    (aq_comm w dj (cd_axis w hj))
  have ji := be_skip w Jb ir (within_trans w bj jr)
  have ni : ¬ SameRow Q i o := by
    rintro io
    obtain ⟨f,hf,Jf⟩ := ji
    exact nJ (ro_proper w (roc_nonnegative w hJ) (roc_nonnegative w hf)
      ((ag_rows w am_refl am_refl io).mp Jf)).1
  have hr := rc_succ hi ir
  have hy := count_add w hr hr rr
  have hv := rc_succ hn nv
  have out := bsp_rough_data w src ht nt
  obtain ⟨α,cut⟩ := bo_exists w (bo_sum_data w out) (rc_null am_refl) hi
  obtain ⟨β,cost⟩ := bo_exists w (bo_sum_data w (bmag_size_data w src)) (rc_null am_refl) hi
  have in' := within_trans w (show Within Q e o i r from ⟨e,count_one w,ir⟩) rn
  have box := be_extent w (byb_mono w src hi hn in' cost read) (byb_rough_box w src ht nt cut cost)
  obtain ⟨γ,hγ,sq⟩ := cd_mul w hr hr
  obtain ⟨δ,hδ,yy⟩ := cd_mul w hy hy
  obtain ⟨η,hη,kγ⟩ := cd_mul w hk hγ
  obtain ⟨θ,_,kδ⟩ := cd_mul w hk hδ
  obtain ⟨ι,_,lη⟩ := cd_mul w hl hη
  obtain ⟨κ,_,lθ⟩ := cd_mul w hl (count_mul w hk hδ kδ)
  obtain ⟨μ,_,tκ⟩ := cd_mul w ht (count_mul w hl (count_mul w hk hδ kδ) lθ)
  obtain ⟨ν,hγ',_⟩ := am_total w (ad_axis w gk) η
  obtain ⟨ξ,uα,_⟩ := am_total w (am_closed w tz hz) α
  rcases rate j i r α γ ν ξ hj bj hi ni ir dj rn cut sq (am_compose w gk kγ hγ') uα with le|done
  case inr => exact .inr done
  have pr := (ri_double w two).mpr rr
  have qγ := aq_quad w pr pr four sq yy
  have qη := packet_commute w kγ qγ kδ
  have qι := packet_commute w lη qη lθ
  have aη := am_compose w ql lη qι
  have cη := am_compose w (aq_comm w at' (cd_axis w ht)) aη tκ
  have μν := be_mono w hη cg (aq_comm w cη (cd_axis w hη)) (aq_comm w hγ' (cd_axis w hη))
  have EK := be_mono w hl (be_mono w hk (be_both w hv hy vy vv yy) kA kδ) lB lθ
  have hE := count_mul w hl (count_mul w hk (count_mul w hv hv vv) kA) lB
  have hN := count_mul w hm (byb_sign_count w read) mx
  obtain ⟨ρ,_,tE⟩ := cd_mul w ht hE
  obtain ⟨σ,_,tN⟩ := cd_mul w ht hN
  obtain ⟨τ,_,tm⟩ := cd_mul w ht hm
  have high := bk_upper w (bq_box_mul w (bq_box_mul w (be_self w ht) cap tz tm)
    box uα (am_compose w tm mx tN))
  exact .inl (be_order w ht nt hE hN tE tN
    (within_trans w (be_mono w ht EK tE tκ) (within_trans w μν (within_trans w le high))))

#print axioms byb_force
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
