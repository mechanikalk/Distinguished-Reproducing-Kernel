import AbcFoldTransfer
import AbcRaisedDescent

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

variable {D' A B F G I J K L S T U V : X}

/-- Index and factor for one difference of powers. -/
def AbcFoldScale (Q : X → X → Prop) (e o d k j V : X) : Prop :=
  ∃ t l u, rc_count Q e o t ∧ IntrinsicSum Q t e d ∧ IntrinsicSum Q k e l ∧
    am_mul Q e o k d u ∧ IntrinsicSum Q u t j ∧ rpow_at Q e o d l V

/-- First apply the simultaneous period t. Two squarings follow.
    The final degree is td. These operations determine the index
    and multiplier independently of any pair of inputs. -/
def AbcFoldCost (Q : X → X → Prop) (e o t d k j F : X) : Prop :=
  ∃ i l b g p E U V, AbcFoldScale Q e o t k i U ∧
    IntrinsicSum Q i e l ∧ IntrinsicSum Q l i b ∧
    IntrinsicSum Q b e g ∧ IntrinsicSum Q g b p ∧ am_mul Q e o t d E ∧
    AbcFoldScale Q e o E p j V ∧ am_mul Q e o V U F

theorem abc_fold_scale (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) :
    ∃ j V, rc_count Q e o j ∧ (¬ SameRow Q j o) ∧ rc_count Q e o V ∧
      (¬ SameRow Q V o) ∧ AbcFoldScale Q e o d k j V := by
  obtain ⟨t,ht,td⟩ := (rc_cases hd).resolve_left nd
  obtain ⟨l,kl⟩ := (an_group w).reversible.toProbeSum.total k e
  obtain ⟨u,j,kd,ut,hj,nj⟩ := abc_raised_index w ht td hk nk
  obtain ⟨V,dl,hV,nV,_⟩ := abc_power w hd nd (rc_succ hk kl)
  exact ⟨j,V,hj,nj,hV,nV,t,l,u,ht,td,kl,kd,ut,dl⟩

theorem abc_fold_cost (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) :
    ∃ j F, rc_count Q e o j ∧ (¬ SameRow Q j o) ∧ rc_count Q e o F ∧
      (¬ SameRow Q F o) ∧ AbcFoldCost Q e o t d k j F := by
  obtain ⟨i,U,hi,_,hU,nU,first⟩ := abc_fold_scale w ht nt hk nk
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨l,il⟩ := plus i e
  obtain ⟨b,lb⟩ := plus l i
  obtain ⟨g,bg⟩ := plus b e
  obtain ⟨p,gp⟩ := plus g b
  have hb := count_add w (rc_succ hi il) hi lb
  have hg := rc_succ hb bg
  have hp := count_add w hg hb gp
  have np := abc_add_live w hg hb (roc_live w hb bg) gp
  obtain ⟨E,hE,td⟩ := cd_mul w ht hd
  obtain ⟨j,V,hj,nj,hV,nV,last⟩ := abc_fold_scale w hE (aq_live w td nt nd) hp np
  obtain ⟨F,hF,VU⟩ := cd_mul w hV hU
  exact ⟨j,F,hj,nj,hF,aq_live w VU nV nU,i,l,b,g,p,E,U,V,first,il,lb,bg,gp,td,last,VU⟩

theorem abc_fold_scale_unique (w : rw_marked Q e o f M D P)
    (a : AbcFoldScale Q e o d k j V) (b : AbcFoldScale Q e o D' K J U)
    (dD : SameRow Q d D') (kK : SameRow Q k K) : SameRow Q j J ∧ SameRow Q V U := by
  obtain ⟨t,l,u,_,td,kl,kd,ut,dl⟩ := a
  obtain ⟨T,L,v,_,TD,KL,KD,vT,DL⟩ := b
  have law := an_group w
  have tT := law.cancel (an_swap w td) (an_swap w TD) dD
  have lL := law.single ((ag_rows w kK am_refl am_refl).mp kl) KL
  have uv := am_congr w kd KD kK dD
  exact ⟨law.single ((ag_rows w uv tT am_refl).mp ut) vT,rpow_congr w dl DL dD lL⟩

theorem abc_fold_cost_unique (w : rw_marked Q e o f M D P)
    (a : AbcFoldCost Q e o t d k j F) (a' : AbcFoldCost Q e o t d k J G) :
    SameRow Q j J ∧ SameRow Q F G := by
  obtain ⟨i,l,b,g,p,E,u,v,first,il,lb,bg,gp,td,last,vu⟩ := a
  obtain ⟨I,L,B,S,q,T,U,V,start,IL,LB,BS,Sq,tD,stop,VU⟩ := a'
  obtain ⟨iI,uU⟩ := abc_fold_scale_unique w first start am_refl am_refl
  have law := an_group w
  have lL := law.single ((ag_rows w iI am_refl am_refl).mp il) IL
  have bB := law.single ((ag_rows w lL iI am_refl).mp lb) LB
  have gS := law.single ((ag_rows w bB am_refl am_refl).mp bg) BS
  have pq := law.single ((ag_rows w gS bB am_refl).mp gp) Sq
  obtain ⟨jJ,vV⟩ := abc_fold_scale_unique w last stop (am_congr w td tD am_refl am_refl) pq
  exact ⟨jJ,am_congr w vu VU vV uU⟩

#print axioms AbcFoldScale
#print axioms AbcFoldCost
#print axioms abc_fold_scale
#print axioms abc_fold_cost
#print axioms abc_fold_scale_unique
#print axioms abc_fold_cost_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
