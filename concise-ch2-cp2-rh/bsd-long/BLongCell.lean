import BLongScale
import BLongWeight
import BLongRamp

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

/-- Apply the per-spacing bound to four entries observed at the
    same positive index. The four representatives may differ. -/
theorem blong_cell (w : rw_marked Q e o f M D P)
    {d₂ d₃ x₂ y₂ z₂ w₁ u₁ : X}
    (data : BOData Q e o G)
    (hr : rc_count Q e o r) (nr' : ¬ SameRow Q r o) (rr : am_mul Q e o r r n)
    (hl : rc_count Q e o l) (ll : IntrinsicSum Q l l c) (nl : am_mul Q e o n l p)
    (nr : am_mul Q e o n r t) (nc : am_mul Q e o n c g)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (one : SameRow Q d d₁) (two : SameRow Q d d₂) (three : SameRow Q d d₃)
    (dx : BLAt Q e o (BLongAfter Q e o r) G n d x)
    (dj : BLongRamp Q e o G r d₁ j)
    (dk : BLongRamp Q e o (BSpSlice Q e o G l) r d₂ k)
    (dh : BSmSize Q e o G d₃ h)
    (cx : am_mul Q e o c x x₂) (pj : am_mul Q e o p j y₂) (tk : am_mul Q e o t k z₂)
    (gh : am_mul Q e o g h w₁) (add : IntrinsicSum Q x₂ y₂ u₁) :
    BCnGap Q e o u₁ z₂ w₁ := by
  have hn := count_mul w hr hr rr
  have hx := (bl_at_data w (blong_after w hr) data hn).2.1 d x hd nd dx
  obtain ⟨y,v,dy,read,yv⟩ := dx
  obtain ⟨i,y',hi,di',dy',iy'⟩ := dj
  obtain ⟨m,z,_,dm,⟨q,y'',hq,dq',dy'',qy'⟩,mz⟩ := dk
  obtain ⟨hh,y''',dy''',sign'⟩ := dh
  have di := (ag_rows w one am_refl am_refl).mpr di'
  have im := (an_group w).cancel di ((ag_rows w two am_refl am_refl).mpr dm) am_refl
  have iy := am_move w iy' am_refl (am_rev (data.2.2 d d₁ y y' hd nd one dy dy')) am_refl
  have iz := am_move w mz (am_rev im) am_refl am_refl
  have dq := am_move w dq' (am_rev two) am_refl am_refl
  have qy := am_move w qy' am_refl (am_rev (data.2.2 d d₂ y y'' hd nd two dy dy'')) am_refl
  have eq := data.2.2 d d₃ y y''' hd nd three dy dy'''
  have sign : SameRow Q y h ∨ IntrinsicSum Q h y o := by
    rcases sign' with yh|hy
    · exact .inl (am_trans eq yh)
    exact .inr ((ag_rows w am_refl eq am_refl).mpr hy)
  obtain ⟨a,ha,ii⟩ := cd_mul w hi hi
  obtain ⟨b,_,na⟩ := cd_mul w hn ha
  obtain ⟨u,dv,_⟩ := am_total w (cd_axis w hd) v
  obtain ⟨s,uu⟩ := (an_group w).reversible.toProbeSum.total u u
  obtain ⟨f',_,dn⟩ := cd_mul w hd hn
  obtain ⟨m',mm⟩ := (an_group w).reversible.toProbeSum.total f' f'
  have gap := blong_weight w hr nr' rr hd nd hi di read ii na dv uu dn mm
  exact blong_scale w hl hr hn hi hq (data.2.1 d y hd nd dy) hx hh sign di dq qy yv iy iz
    ii na dv uu dn mm gap ll nl nr nc cx pj tk gh add

#print axioms blong_cell
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
