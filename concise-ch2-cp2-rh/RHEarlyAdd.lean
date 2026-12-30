import RHEarlyUnique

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
variable {H G A B U V R S N T : X → X → Prop}

/-- Add along the reference axis by using the same slide on the
    blank and on the input. The input can be off the axis. -/
def AxisSum (Q : X → X → Prop) (f o a x u : X) :=
  ∃ M, Slide Q f M ∧ M o a ∧ M x u

theorem axis_slide_sat (m : Slide Q f M) :
    Slide Q f (fun x y => ∃ z, M x z ∧ SameRow Q z y) := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro x
    obtain ⟨y,xy⟩ := m.toParallel.total x
    exact ⟨y,y,xy,am_refl⟩
  · intro y
    obtain ⟨x,xy⟩ := m.toParallel.onto y
    exact ⟨x,y,xy,am_refl⟩
  · rintro k x y u v nk ⟨a,xa,au⟩ ⟨b,yb,bv⟩
    exact (m.toParallel.compare nk xa yb).trans
      ⟨fun h t kt => (au t).symm.trans ((h t kt).trans (bv t)),
       fun h t kt => (au t).trans ((h t kt).trans (bv t).symm)⟩
  rintro x y ⟨a,xa,ay⟩ t ft
  exact (m.along xa t ft).trans (ay t)

theorem axis_slide_back (m : Slide Q f M) : Slide Q f (fun x y => M y x) :=
  ⟨parallel_reverse m.toParallel,fun h t ft => (m.along h t ft).symm⟩

theorem axis_slide_chain (m : Slide Q f M) (n : Slide Q f N) :
    Slide Q f (fun x z => ∃ y, M x y ∧ N y z) := by
  refine ⟨chain_parallel m.toParallel n.toParallel,?_⟩
  rintro x z ⟨y,xy,yz⟩ t ft
  exact (m.along xy t ft).trans (n.along yz t ft)

theorem axis_sum_left (o f x : X) : AxisSum Q f o o x x := by
  refine ⟨Eq,⟨⟨fun y => ⟨y,rfl⟩,fun y => ⟨y,rfl⟩,?_⟩,?_⟩,rfl,rfl⟩
  · rintro _ _ _ _ _ _ rfl rfl
    exact Iff.rfl
  rintro _ _ rfl _ _
  exact Iff.rfl

theorem axis_sum_move (sym : ∀ x y, Q x y → Q y x) (h : AxisSum Q f o a x u)
    (ab : SameRow Q a b) (xy : SameRow Q x y) (uv : SameRow Q u v) :
    AxisSum Q f o b y v := by
  obtain ⟨M,m,oa,xu⟩ := h
  obtain ⟨z,yz⟩ := m.toParallel.total y
  have uz := pmx_row sym (pmx_of m.toParallel) xu yz xy
  exact ⟨_,axis_slide_sat m,⟨a,oa,ab⟩,z,yz,am_trans (am_rev uz) uv⟩

/-- Paired changes pull back every comparison before and after the
    slide, so they transport the addition rule. -/
theorem axis_slide_pair (sym : ∀ x y, Q x y → Q y x) (m : Slide Q f M)
    (p : sc_pair Q H G) :
    Slide Q f (fun x y => ∃ a b, H a x ∧ M a b ∧ H b y) := by
  have fw : ContactForward Q f M :=
    ⟨m.toParallel.total,fun nk h g => (m.toParallel.compare nk h g).mp,m.along⟩
  obtain ⟨s,onto⟩ := contact_conjugate sym fw p
  refine ⟨⟨s.1,onto m.toParallel.onto,?_⟩,s.2.2⟩
  rintro k x y u v nk ⟨a,b,ax,ab,bu⟩ ⟨c,d,cy,cd,dv⟩
  exact ⟨s.2.1 nk ⟨a,b,ax,ab,bu⟩ ⟨c,d,cy,cd,dv⟩,
    fun h => hs_pair_same sym (rb_shift_back p) ax cy
      ((m.toParallel.compare nk ab cd).mpr (hs_pair_same sym p bu dv h))⟩

theorem axis_sum_pair (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (p : sc_pair Q H G) (h : AxisSum Q f o a x u) (ab : H a b) (xy : H x y) (uv : H u v) :
    AxisSum Q f o b y v := by
  obtain ⟨M,m,oa,xu⟩ := h
  obtain ⟨C,q,sat⟩ := ge_saturate p
  obtain ⟨t,ot⟩ := p.1.1 o
  have z := (sc_origin p ot).mp zero
  have oo := sat o t o ot (fun i => ⟨fun k => (z i k).elim,fun k => (zero i k).elim⟩)
  exact ⟨_,axis_slide_pair sym m q,
    ⟨o,a,oo,oa,sat _ _ _ ab am_refl⟩,x,u,sat _ _ _ xy am_refl,xu,sat _ _ _ uv am_refl⟩

#print axioms AxisSum
#print axioms axis_slide_sat
#print axioms axis_slide_back
#print axioms axis_slide_chain
#print axioms axis_sum_left
#print axioms axis_sum_move
#print axioms axis_slide_pair
#print axioms axis_sum_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
