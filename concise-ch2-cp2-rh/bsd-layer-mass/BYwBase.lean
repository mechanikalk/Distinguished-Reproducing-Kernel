import BYwTurn
import BYwShift
import BYwLarge1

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

/-- At the first negative power the preceding entry is nonnegative. -/
theorem byw_first (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (unit : F e e) (hp : CountPrime Q e o p)
    (red : BSpRed Q e o F p) :
    ∃ i j x u a d, rpow_at Q e o p i x ∧ rpow_at Q e o p j u ∧
      am_mul Q e o p x u ∧ F x a ∧ rc_count Q e o a ∧ F u d ∧ Smaller Q e o d o := by
  obtain ⟨r,m,z,pow,_,mz,bad⟩ := red
  obtain ⟨k,j,u,d,hk,kj,_,pu,ud,neg,prev⟩ :=
    (blj_first w data unit hp (rpow_count pow)).resolve_left
      (fun clean => blj_conflict w (clean r m z pow (bo_inside w) mz) bad)
  obtain ⟨i,x,px,ij,xu⟩ := (rpow_cases pu).resolve_left (fun h => roc_live w hk kj h.1)
  obtain ⟨a,xa⟩ := data.1 x (bmo_count w hp.1 px) (bmo_live w hp.2.1 px)
  have ik := rc_injective w ij kj am_refl
  exact ⟨i,j,x,u,a,d,px,pu,xu,xa,prev k x a (rpow_move w px am_refl ik am_refl)
    (bo_inside w) xa,ud,neg⟩

/-- The determinant supplies a large entry. If it is positive, the
    first negative power shifts it into two places that cannot both
    stay above the requested negative bound. -/
theorem byw_base (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (two : IntrinsicSum Q e e b) (four : am_mul Q e o b b q) (gt : Smaller Q e o q p)
    (red : BSpRed Q e o (BUCoeff Q e o A B h) p) :
    BYwRed Q e o b p (BUCoeff Q e o A B h) := by
  intro c hc
  have data := (bu_reading w hA hB mask).1
  have unit : BUCoeff Q e o A B h e e := bu_start am_refl am_refl
  have plus := (an_group w).reversible.toProbeSum.total
  have hb := rc_succ (count_one w) two
  have nb := ri_two_live w two
  obtain ⟨i,j,x,u,a,d,px,pu,xu,xa,ha,ud,neg⟩ := byw_first w data unit hp red
  obtain ⟨α,hα,pa⟩ := cd_mul w hp.1 ha
  obtain ⟨β,bj,hβ⟩ := bmo_pow w hb (rpow_count pu)
  have nβ := bmo_live w nb bj
  obtain ⟨t,add⟩ := plus β α
  have ht := count_add w hβ hα add
  obtain ⟨μ,hμ,ct⟩ := cd_mul w hc ht
  obtain ⟨m,me⟩ := plus μ e
  have hm := rc_succ hμ me
  obtain ⟨k,v,V,g,l,pv,bv,vg,mV,big⟩ := byw_large w hA hB mask hp keep two four gt hm
  have hv := bmo_count w hp.1 pv
  have nv := bmo_live w hp.2.1 pv
  have hV := bmo_count w hb bv
  obtain ⟨r,hr,cV⟩ := cd_mul w hc hV
  obtain ⟨rl,allow⟩ := byw_allowance w hc hα hβ nβ add ct me hV mV cV
  obtain ⟨s,gr⟩ := plus g r
  have whole := data.2.1 v g hv nv vg
  rcases bul_sign w (whole_add w whole (.inl hr) gr) with hs|small
  · obtain ⟨hg,high⟩ := byw_side w whole rl gr hs big
    have nk : ¬ SameRow Q k o := by
      intro ko
      have ve := (rpow_zero_iff w (cd_axis w hp.1) ko).mp pv
      have ge := data.2.2 v e g e hv nv ve vg unit
      exact high (within_trans w
        (show Within Q e o g e from ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr ge⟩)
        (be_pos w (count_mul w hm hV mV) (aq_live w mV (roc_live w hμ me) (bmo_live w nb bv))))
    obtain ⟨j₁,y,py,jk,yv⟩ := (rpow_cases pv).resolve_left (fun h => nk h.1)
    obtain ⟨j₂,Y,bY,ik,YV⟩ := (rpow_cases bv).resolve_left (fun h => nk h.1)
    have hY := bmo_count w hb bY
    have yV := rpow_move w bY am_refl (rc_injective w ik jk am_refl) am_refl
    have le := be_mono w hY (be_pos w hb nb) (am_one_right w (cd_axis w hY))
      (aq_comm w YV (cd_axis w hY))
    have hy := bmo_count w hp.1 py
    have ny := bmo_live w hp.2.1 py
    obtain ⟨f₁,yf⟩ := data.1 y hy ny
    obtain ⟨δ,hδ,cY⟩ := cd_mul w hc hY
    obtain ⟨η,fy⟩ := plus f₁ δ
    rcases bul_sign w (whole_add w (data.2.1 y f₁ hy ny yf) (.inl hδ) fy) with hη|bad
    · obtain ⟨n,hn,uv⟩ := cd_mul w (bmo_count w hp.1 pu) hv
      have nn := aq_live w uv (bmo_live w hp.2.1 pu) nv
      obtain ⟨z,nz⟩ := data.1 n hn nn
      obtain ⟨N,hN,βV⟩ := cd_mul w hβ hV
      obtain ⟨I',jK⟩ := plus j k
      have pn := rpow_add w pu pv jK uv
      have bN := rpow_add w bj bv jK βV
      obtain ⟨ρ,hρ,cN⟩ := cd_mul w hc hN
      obtain ⟨σ,zr⟩ := plus z ρ
      rcases bul_sign w (whole_add w (data.2.1 n z hn nn nz) (.inl hρ) zr) with hσ|bad
      · obtain ⟨τ,af,_⟩ := am_total w (cd_axis w ha) f₁
        obtain ⟨ξ,pt,_⟩ := am_total w (cd_axis w hp.1) τ
        obtain ⟨χ,dg,_⟩ := am_total w (am_star_axis w
          (whole_real w (data.2.1 u d (bmo_count w hp.1 pu) (bmo_live w hp.2.1 pu) ud))) g
        have eq := byw_shift w hA hB mask hp keep px hy ny xu yv uv xa yf ud vg nz af pt dg
        obtain ⟨κ,_,αδ⟩ := cd_mul w hα hδ
        obtain ⟨ω,ρκ⟩ := plus ρ κ
        have gw := byw_turn w hg hα neg dg (am_compose w pa af pt) eq αδ ρκ zr fy hσ hη
        exact (high (within_trans w gw (allow Y N ρ δ κ ω le βV cN cY αδ ρκ))).elim
      exact ⟨I',n,N,z,ρ,σ,pn,bN,nz,cN,zr,bad⟩
    exact ⟨j₁,y,Y,f₁,δ,η,py,yV,yf,cY,fy,bad⟩
  exact ⟨k,v,V,g,r,s,pv,bv,vg,cV,gr,small⟩

#print axioms byw_first
#print axioms byw_base
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
