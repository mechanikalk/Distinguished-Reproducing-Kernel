import RHFrameReturn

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

theorem area_right (w : rw_marked Q e o f M D P)
    (xy : wa Q e f o x y a) (xz : wa Q e f o x z b)
    (yz : IntrinsicSum Q y z u) (ab : IntrinsicSum Q a b c) : wa Q e f o x u c := by
  obtain ⟨i,ai,_⟩ := (an_group w).inverse a
  obtain ⟨j,bj,_⟩ := (an_group w).inverse b
  obtain ⟨k,ij⟩ := (an_group w).reversible.toProbeSum.total i j
  have zero := ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1
  exact wa_flip w (wa_add w (wa_flip w xy ai) (wa_flip w xz bj) yz ij)
    (an_swap w (raq_medial w ai bj ab ij zero))

theorem area_scale_right (w : rw_marked Q e o f M D P)
    (xy : wa Q e f o x y a) (by' : am_mul Q e o b y u)
    (ba : am_mul Q e o b a c) : wa Q e f o x u c := by
  obtain ⟨i,ai,_⟩ := (an_group w).inverse a
  obtain ⟨j,bi,_⟩ := am_total w (ad_axis w by') i
  exact wa_flip w (wa_scale w (wa_flip w xy ai) by' bi)
    (an_swap w (ag_distrib w ai ba bi (am_zero_right w (ad_axis w by'))))

/-- The two columns may be singular. The output is their signed area. -/
theorem area_change (w : rw_marked Q e o f M D P)
    (uv : wa Q e f o u v m) (left : FrameSum Q e o u v a b x)
    (right : FrameSum Q e o u v c d y)
    (minor : hp_minor Q e o a b c d n) (nm : am_mul Q e o n m r) :
    wa Q e f o x y r := by
  obtain ⟨i,j,au,bv,ij⟩ := left
  obtain ⟨k,l,cu,dv,kl⟩ := right
  obtain ⟨p,q,ad,bc,qn⟩ := minor
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨t,pm,_⟩ := am_total w (am_closed w ad (ad_axis w dv)) m
  obtain ⟨s,qm,_⟩ := am_total w (am_closed w bc (ad_axis w cu)) m
  obtain ⟨A,am',_⟩ := am_total w (ad_axis w au) m
  obtain ⟨C,cm,_⟩ := am_total w (ad_axis w cu) m
  obtain ⟨_,da,_⟩ := am_total w (ad_axis w dv) A
  have il := area_scale_right w (wa_scale w uv au am') dv
    (am_move w da am_refl am_refl (am_rev (am_assoc w (aq_comm w ad (ad_axis w dv)) am' pm da)))
  obtain ⟨_,bC,_⟩ := am_total w (ad_axis w bv) C
  have kj := area_scale_right w (wa_scale w uv cu cm) bv
    (am_move w bC am_refl am_refl (am_rev (am_assoc w bc cm qm bC)))
  have ik := area_scale_right w (wa_scale w (wa_self w u) au (am_zero_right w (ad_axis w au)))
    cu (am_zero_right w (ad_axis w cu))
  have jl := area_scale_right w (wa_scale w (wa_self w v) bv (am_zero_right w (ad_axis w bv)))
    dv (am_zero_right w (ad_axis w dv))
  obtain ⟨B,sB,_⟩ := (an_group w).inverse s
  have sr := ad_right w (an_group w) qn qm nm pm
  have tr := ro_back w (an_swap w sr) sB
  exact wa_add w (area_right w ik il kl (zero t).1)
    (area_right w (wa_flip w kj sB) jl kl (zero B).2) ij tr

def PlaneDet (Q : X → X → Prop) (e o f : X) (R : X → X → Prop) (s : X) :=
  ∃ x y, R e x ∧ R f y ∧ wa Q e f o x y s

/-- A graph that takes any two linear combinations to the corresponding
    combinations of the images of the basis scales all areas by its determinant. -/
theorem area_all (w : rw_marked Q e o f M D P)
    (det : PlaneDet Q e o f R d)
    (linear : ∀ a b x y u v, FrameSum Q e o e f a b x →
      R e u → R f v → R x y → FrameSum Q e o u v a b y)
    (xy : wa Q e f o x y n) (xp : R x p) (yq : R y q) (dn : am_mul Q e o d n r) :
    wa Q e f o p q r := by
  obtain ⟨u,v,eu,fv,uv⟩ := det
  obtain ⟨a,b,i,ra,rb,bi,ai⟩ := av_coordinates w x
  obtain ⟨c,k,j,rc,rk,kj,cj⟩ := av_coordinates w y
  have ax : FrameSum Q e o e f a b x := ⟨a,i,am_one_right w ra,bi,ai⟩
  have cy : FrameSum Q e o e f c k y := ⟨c,j,am_one_right w rc,kj,cj⟩
  obtain ⟨m,minor⟩ := hp_minor_total w ra rb c k
  have rm := hp_minor_axis w rc rk minor
  have mn := wa_unique w (area_change w (wa_unit w) ax cy minor (am_one_right w rm)) xy
  exact area_change w uv (linear _ _ _ _ _ _ ax eu fv xp)
    (linear _ _ _ _ _ _ cy eu fv yq) minor (aq_comm w (am_move w dn am_refl (am_rev mn) am_refl) rm)

#print axioms area_right
#print axioms area_scale_right
#print axioms area_change
#print axioms PlaneDet
#print axioms area_all
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
