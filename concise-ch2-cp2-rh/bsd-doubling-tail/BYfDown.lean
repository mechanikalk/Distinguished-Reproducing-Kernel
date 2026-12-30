import BYfSide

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

/-- One fixed sign with the weighted bound suffices for both
    signs of the unweighted square test at the preceding depth. -/
theorem byf_down (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (swing : BYfFar Q e o F) (side : BYfSide Q e o F) : BOThin Q e o F := by
  intro m hm nm
  have grp := an_group w
  obtain ⟨k,c,d,km,hk,hc,hd,bound⟩ := byf_side w side hm
  obtain ⟨j,kj⟩ := grp.reversible.onto k o
  have jm : SameRow Q j m ∨ IntrinsicSum Q j m o := by
    rcases km with eq|neg
    · exact .inr (an_swap w ((ag_rows w eq am_refl am_refl).mp kj))
    exact .inl (grp.cancel kj neg am_refl)
  have hj : Whole Q e o j := by
    rcases jm with eq|neg
    · exact .inl (count_move w hm (am_rev eq))
    exact .inr ⟨m,hm,an_swap w neg⟩
  obtain ⟨b,hb,force⟩ := swing m c e d hm nm hc (count_one w) hd
  obtain ⟨q,hq,weight⟩ := byf_cover w hc
  obtain ⟨r,hr,both⟩ := bb_middle_after w hq hd
  obtain ⟨l,hl,after⟩ := bb_middle_after w hb hr
  refine ⟨l,hl,?_⟩
  intro n u y s hn nz ln read mu nn
  obtain ⟨bn,rn,_⟩ := after n ln
  obtain ⟨qn,dn,_⟩ := both n rn
  obtain ⟨p,ok,hp,np,cp⟩ := weight n qn
  obtain ⟨x,ku,_⟩ := am_total w (am_star_axis w (whole_real w hk)) u
  obtain ⟨z,ju,_⟩ := am_total w (am_star_axis w (whole_real w hj)) u
  have hs := count_mul w hn hn nn
  obtain ⟨t,_,ct⟩ := cd_mul w hc hs
  obtain ⟨v,_,ps⟩ := cd_mul w hp hs
  obtain ⟨a,px,_⟩ := am_total w (cd_axis w hp) x
  have hu := bo_signed w (bo_sum_data w data) read
  have xs := bcd_order w hp np (whole_mul w hk hu ku) (.inl hs) px ps
    (within_trans w (bound n u x p a s t hn nz dn read ku ok px nn ct)
      (be_mono w hs cp (aq_comm w ct (cd_axis w hs)) (aq_comm w ps (cd_axis w hs))))
  rcases bds_bound w (whole_mul w hj hu ju) (count_mul w hn hn nn) with large|zs
  · obtain ⟨i,_,v,a,g,y,l,t,hi,ni,⟨r,hr,_,dr⟩,_,_,old,kv,wt,ga,ii,cl,high⟩ :=
      force n u s j k z hn nz bn read nn jm (an_swap w kj) ju large
    exact (read_no_back w high (bound i v a g y l t hi ni ⟨r,hr,dr⟩ old kv wt ga ii cl)).elim
  have xz := ad_right w grp kj ku ju am_zero_left
  have box := bds_box w (whole_mul w hk hu ku) xz xs zs
  rcases km with eq|neg
  · exact bo_box w (am_congr w ku mu eq am_refl) box
  exact be_neg w (ad_right w grp neg ku mu am_zero_left) box

#print axioms byf_down
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
