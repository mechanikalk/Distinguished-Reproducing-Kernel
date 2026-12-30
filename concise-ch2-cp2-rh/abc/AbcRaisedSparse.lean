import AbcRaisedPair

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f d i t : X}

/-- Positive coprime sums of two powers of degree d up to height Y. -/
def AbcRaisedBelow (Q : X → X → Prop) (e o d Y x y z : X) : Prop :=
  AbcRaisedPair Q e o d x y ∧ Within Q e o z Y ∧ ∃ m s, AbcPoint Q e o x y z m s

/-- When d = 2i + 1, a ceiling Y ≤ B^d leaves both bases below B.
    A pair of bases fits below W = B², with W^i = B^(2i). -/
theorem abc_raised_sparse (w : rw_marked Q e o f M D P)
    (hi : rc_count Q e o i) (ii : IntrinsicSum Q i i t) (td : IntrinsicSum Q t e d)
    (L : X) (hL : rc_count Q e o L) :
    ∃ T, rc_count Q e o T ∧ (¬ SameRow Q T o) ∧
      ∀ Y, rc_count Q e o Y → Smaller Q e o T Y →
        ∃ W U V, rc_count Q e o W ∧ rpow_at Q e o W i U ∧ am_mul Q e o L U V ∧
          Smaller Q e o V Y ∧ AbcAtMost Q e o W (AbcRaisedBelow Q e o d Y) := by
  obtain ⟨F,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have ht := count_add w hi hi ii
  have less : Smaller Q e o t d := ⟨e,count_one w,am_one_live w,td⟩
  obtain ⟨T,hT,nT,room⟩ := abc_ceiling_room w two (count_one w) (rc_succ ht td) ht less L hL
  refine ⟨T,hT,nT,?_⟩
  intro Y hY TY
  obtain ⟨B,H,U,V,hB,_,_,BH,YH,BU,_,_,LU,VY⟩ := room Y hY TY
  obtain ⟨W,hW,BB⟩ := cd_mul w hB hB
  obtain ⟨p,_,Bi,_⟩ := rpow_total w (cd_axis w hB) hi
  have Wi := (rpow_product w BB Bi Bi).mpr ((rpow_add_iff w Bi Bi ii).mp BU)
  refine ⟨W,U,V,hW,Wi,LU,VY,?_⟩
  refine abc_slope_list w (R := fun x y _ j => ∃ a b,
    rpow_at Q e o a d x ∧ rpow_at Q e o b d y ∧ CountDivision Q e o B j a b) hW ?_ ?_
  · rintro x y z ⟨⟨a,b,ha,hb,ax,by'⟩,zY,_,_,point⟩
    obtain ⟨hx,hy,nx,ny,_,sum,_⟩ := point
    have zH := within_trans w zY YH
    have xz : Smaller Q e o x z := ⟨y,hy,ny,sum⟩
    have yz : Smaller Q e o y z := ⟨x,hx,nx,an_swap w sum⟩
    have aB := (abc_order w hB ha).resolve_left
      (fun Ba => read_no_back w xz (within_trans w zH (abc_power_mono w hB ha Ba BH ax)))
    have bB := (abc_order w hB hb).resolve_left
      (fun Bb => read_no_back w yz (within_trans w zH (abc_power_mono w hB hb Bb BH by')))
    obtain ⟨j,hj,code,jW⟩ := abc_append w hB ha hb aB bB BB
    exact ⟨j,hj,jW,a,b,ax,by',code⟩
  rintro x y z u v h j k ⟨_,_,_,_,left⟩ ⟨_,_,_,_,right⟩ _
    ⟨a,b,ax,by',first⟩ ⟨A,C,Au,Cv,second⟩ jk
  obtain ⟨aA,bC⟩ := abc_decode w hB first second jk
  have xu := rpow_congr w ax Au aA am_refl
  have yv := rpow_congr w by' Cv bC am_refl
  exact ⟨xu,yv,(abc_point_unique w left right xu yv).1⟩

#print axioms AbcRaisedBelow
#print axioms abc_raised_sparse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
