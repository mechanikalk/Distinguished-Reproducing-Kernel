import BYfWeight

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

/-- Opposite readings occur above an arbitrary initial segment and
    below an arbitrary fraction, at the original endpoint square
    divided by the weight. All parameters precede the cutoff. -/
def BYfFar (Q : X → X → Prop) (e o : X) (F : X → X → Prop) : Prop :=
  ∀ m c r d, rc_count Q e o m → ¬ SameRow Q m o → rc_count Q e o c →
    rc_count Q e o r → rc_count Q e o d → ∃ b, rc_count Q e o b ∧ ∀ n u s k j x,
      rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n → BOTotal Q e o F n u →
      am_mul Q e o n n s → (SameRow Q k m ∨ IntrinsicSum Q k m o) →
      IntrinsicSum Q k j o → am_mul Q e o k u x → Smaller Q e o s x →
      ∃ i a v y w' z t g, rc_count Q e o i ∧ ¬ SameRow Q i o ∧ Smaller Q e o d i ∧
        am_mul Q e o r i a ∧ Within Q e o a n ∧ BOTotal Q e o F i v ∧
        am_mul Q e o j v y ∧ BYfWeight Q e o i w' ∧ am_mul Q e o w' y z ∧
        am_mul Q e o i i t ∧ am_mul Q e o c t g ∧ Smaller Q e o g z

theorem byf_far (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (swing : BYfSwing Q e o F) : BYfFar Q e o F := by
  intro m c r d hm nm hc hr hd
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨A,hA,early⟩ := bds_finite w (bo_sum_data w (bo_sum_data w data)) hd
  obtain ⟨B,hB,weights⟩ := byf_finite w hd
  obtain ⟨E,hE,ma⟩ := cd_mul w hm hA
  obtain ⟨J,hJ,be⟩ := cd_mul w hB hE
  obtain ⟨L₀,cc⟩ := plus c c
  have hL := count_add w hc hc cc
  obtain ⟨N,lj⟩ := plus L₀ J
  have hN := count_add w hL hJ lj
  obtain ⟨b,hb,force⟩ := swing m N r hm nm hN hr
  refine ⟨b,hb,?_⟩
  intro n u s k j x hn nz bn total nn km kj ku large
  obtain ⟨i,a,v,δ,ι,p,l,h,β,ξ,θ,η,z,f',hi,ni,ri,an',old,two,pow,jl,lh,pp,ib,
    ⟨q,iq,pq⟩,lk,hx,np,tv,ei,high⟩ := force n u s k j x hn nz bn total nn km kj ku large
  have hp := bmo_count w (rc_succ (count_one w) two) pow
  have hl := count_add w (rpow_count pow) (rc_succ (count_one w) two) jl
  obtain ⟨w',_,hl'⟩ := cd_mul w (rc_succ hl lh) hl
  have weight : BYfWeight Q e o i w' := ⟨δ,ι,p,l,h,β,q,two,pow,jl,lh,hl',pp,ib,iq,pq⟩
  have hj : Whole Q e o j := by
    rcases km with eq|neg
    · exact .inr ⟨m,hm,(ag_rows w eq am_refl am_refl).mp kj⟩
    exact .inl (count_move w hm (grp.cancel neg kj am_refl))
  obtain ⟨y,jv,_⟩ := am_total w (am_star_axis w (whole_real w hj)) v
  have wy := bhc_assoc w (am_compose w hl' lk hx) jv tv
  obtain ⟨t,ht,ii⟩ := cd_mul w hi hi
  obtain ⟨g,_,ct⟩ := cd_mul w hc ht
  obtain ⟨a',_,ci⟩ := cd_mul w hc hi
  obtain ⟨b',_,cp⟩ := cd_mul w hc hp
  obtain ⟨l',_,lp⟩ := cd_mul w hL hp
  have cb := aq_comm w (am_compose w ((ri_double w two).mpr pp) (aq_comm w cp (cd_axis w hp))
    ((ri_double w two).mpr (ad_right w grp cc cp cp lp))) (cd_axis w hc)
  have cl := be_mono w hc ib ci cb
  have ce := within_trans w cl (be_mono w hp ⟨J,hJ,lj⟩ (aq_comm w lp (cd_axis w hp)) (aq_comm w np (cd_axis w hp)))
  have gf := be_mono w hi ce (packet_commute w ci ii ct) (aq_comm w ei (cd_axis w hi))
  refine ⟨i,a,v,y,w',z,t,g,hi,ni,?_,ri,an',old,jv,weight,wy,ii,ct,bh_then w gf high⟩
  rcases bds_bound w (.inl hi) hd with di|id'
  · exact di
  have jm : Box Q e o j m := by
    refine ⟨m,hm,bo_inside w,?_⟩
    rcases km with eq|neg
    · exact .inr ((ag_rows w eq am_refl am_refl).mp kj)
    exact .inl (grp.cancel kj neg am_refl)
  obtain ⟨hw,wb⟩ := weights i w' id' weight
  have zj := bmo_mul w hw hE wb (bk_upper w (bq_box_mul w jm (early i v hi ni id' old) jv ma)) wy be
  have ne := be_mono w hN (be_pos w hp (bmo_live w (ri_two_live w two) pow))
    (am_one_right w (cd_axis w hN)) np
  have ef := be_mono w (count_mul w hN hp np) (be_pos w hi ni)
    (am_one_right w (ad_axis w ei)) ei
  exact (read_no_back w high (within_trans w zj (within_trans w ⟨L₀,hL,an_swap w lj⟩
    (within_trans w ne ef)))).elim

#print axioms BYfFar
#print axioms byf_far
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
