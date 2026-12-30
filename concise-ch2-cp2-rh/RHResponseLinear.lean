import RHChartReturn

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

variable {K L : X → X → X → Prop} {g h : X}
variable {A B C E F G H I J S T U V W Y Z : X}
variable {R S : X → X → Prop} {sign : Bool} {N : X}

theorem blend_unique (w : rw_marked Q e o f M D P)
    (p : FrameSum Q e o x y a b u) (q : FrameSum Q e o x y c d v)
    (ac : SameRow Q a c) (bd : SameRow Q b d) : SameRow Q u v := by
  obtain ⟨_,_,ax,by',sum⟩ := p
  obtain ⟨_,_,cx,dy,other⟩ := q
  exact (an_group w).single ((ag_rows w (am_congr w ax cx ac am_refl)
    (am_congr w by' dy bd am_refl) am_refl).mp sum) other

theorem blend_move (w : rw_marked Q e o f M D P)
    (p : FrameSum Q e o x y a b u) (xz : SameRow Q x z)
    (yt : SameRow Q y t) (uv : SameRow Q u v) : FrameSum Q e o z t a b v := by
  obtain ⟨_,_,ax,by',sum⟩ := p
  exact ⟨_,_,am_move w ax am_refl xz am_refl,am_move w by' am_refl yt am_refl,
    (ag_rows w am_refl am_refl uv).mp sum⟩

theorem blend_scale (w : rw_marked Q e o f M D P)
    (p : FrameSum Q e o x y a b u) (ta : am_mul Q e o t a i) (tb : am_mul Q e o t b j)
    (tu : am_mul Q e o t u v) : FrameSum Q e o x y i j v := by
  obtain ⟨l,m,ax,by',sum⟩ := p
  obtain ⟨_,tl,_⟩ := am_total w (ad_axis w tu) l
  obtain ⟨_,tm,_⟩ := am_total w (ad_axis w tu) m
  exact ⟨_,_,am_compose w ta ax tl,am_compose w tb by' tm,ag_distrib w sum tl tm tu⟩

theorem blend_sum (w : rw_marked Q e o f M D P)
    (p : FrameSum Q e o x y a b u) (q : FrameSum Q e o x y c d v)
    (ac : IntrinsicSum Q a c i) (bd : IntrinsicSum Q b d j)
    (uv : IntrinsicSum Q u v z) : FrameSum Q e o x y i j z := by
  obtain ⟨_,_,ax,by',sum⟩ := p
  obtain ⟨_,_,cx,dy,other⟩ := q
  obtain ⟨_,ix,_⟩ := am_total w (an_sum_axis w (ad_axis w ax) (ad_axis w cx) ac) x
  obtain ⟨_,jy,_⟩ := am_total w (an_sum_axis w (ad_axis w by') (ad_axis w dy) bd) y
  exact ⟨_,_,ix,jy,raq_medial w sum other (ad_right w (an_group w) ac ax cx ix)
    (ad_right w (an_group w) bd by' dy jy) uv⟩

theorem scalar_swap (w : rw_marked Q e o f M D P)
    (ax : am_mul Q e o a x i) (bx : am_mul Q e o b x j) (bi : am_mul Q e o b i t) :
    am_mul Q e o a j t := by
  obtain ⟨_,ab,_⟩ := am_total w (ad_axis w ax) b
  exact az_exchange w (aq_comm w ab (ad_axis w bx)) ab ax bx bi

theorem back_scale_vector (w : rw_marked Q e o f M D P)
    (p : ChartBack Q e o sign x y u v) (au : am_mul Q e o a u i)
    (av : am_mul Q e o a v j) : ChartBack Q e o sign x y i j := by
  obtain ⟨_,t,base,h,dt⟩ := p
  obtain ⟨_,at',_⟩ := am_total w (ad_axis w au) t
  exact ⟨_,_,base,tilt_scale w h au at',scalar_swap w dt at' av⟩

theorem back_sum_vector (w : rw_marked Q e o f M D P)
    (p : ChartBack Q e o sign x y u v) (q : ChartBack Q e o sign x y i j)
    (ui : IntrinsicSum Q u i a) (vj : IntrinsicSum Q v j b) :
    ChartBack Q e o sign x y a b := by
  obtain ⟨d,t,base,h,dt⟩ := p
  obtain ⟨_,s,other,g,ls⟩ := q
  obtain ⟨k,ts⟩ := (an_group w).reversible.toProbeSum.total t s
  obtain ⟨_,dk,_⟩ := am_total w (hs_axis w base) k
  have eq := (an_group w).single
    (ag_distrib w ts dt (am_move w ls (hs_unique w other base) am_refl am_refl) dk) vj
  exact ⟨d,k,base,tilt_sum w h g ui ts,am_move w dk am_refl am_refl eq⟩

theorem response_linear (w : rw_marked Q e o f M D P)
    (p : FirstResponse Q e o sign x y u i) (q : FirstResponse Q e o sign x y v j)
    (r : FrameSum Q e o u v a b t) (s : FrameSum Q e o i j a b z) :
    FirstResponse Q e o sign x y t z := by
  obtain ⟨live,h⟩ := (response_iff w).mp p
  obtain ⟨_,g⟩ := (response_iff w).mp q
  obtain ⟨_,_,au,bv,uv⟩ := r
  obtain ⟨_,_,ai,bj,ij⟩ := s
  exact (response_iff w).mpr ⟨live,back_sum_vector w
    (back_scale_vector w h ai au) (back_scale_vector w g bj bv) ij uv⟩

#print axioms blend_unique
#print axioms blend_move
#print axioms blend_scale
#print axioms blend_sum
#print axioms scalar_swap
#print axioms back_scale_vector
#print axioms back_sum_vector
#print axioms response_linear
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
