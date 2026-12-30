import BVSquare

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X}
variable {U' V' : X → Prop}

/-- Supply a single positive exception count for all subsequent tests. -/
def BVOutside (Q : X → X → Prop) (e o : X) (H : X → Prop) : Prop :=
  ∃ m, rc_count Q e o m ∧ ¬ SameRow Q m o ∧
    ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p m → H p

theorem bv_all (w : rw_marked Q e o f M D P)
    (all : ∀ p, CountPrime Q e o p → U' p) : BVOutside Q e o U' :=
  ⟨e,count_one w,am_one_live w,fun p hp _ => all p hp⟩

theorem bv_keep (hh : rc_count Q e o h) (nh : ¬ SameRow Q h o) :
    BVOutside Q e o (fun p => ¬ CountDvd Q e o p h) :=
  ⟨h,hh,nh,fun _ _ hit => hit⟩

theorem bv_join (w : rw_marked Q e o f M D P)
    (left : BVOutside Q e o U') (right : BVOutside Q e o V') :
    BVOutside Q e o (fun p => U' p ∧ V' p) := by
  obtain ⟨a,ha,na,one⟩ := left
  obtain ⟨b,hb,nb,two⟩ := right
  obtain ⟨m,hm,ab⟩ := cd_mul w ha hb
  exact ⟨m,hm,aq_live w ab na nb,fun p hp pm =>
    ⟨one p hp (fun hit => pm (cd_trans w hit ⟨b,hb,ab⟩)),
      two p hp (fun hit => pm (cd_trans w hit ⟨a,ha,aq_comm w ab (cd_axis w hb)⟩))⟩⟩

theorem bv_map (before : BVOutside Q e o U')
    (next : ∀ p, CountPrime Q e o p → U' p → V' p) : BVOutside Q e o V' := by
  obtain ⟨m,hm,nm,old⟩ := before
  exact ⟨m,hm,nm,fun p hp pm => next p hp (old p hp pm)⟩

/-- The remaining primes include a prime with the earlier cubic return. -/
theorem bv_witness (w : rw_marked Q e o f M D P) (out : BVOutside Q e o U') :
    ∃ p a, CountPrime Q e o p ∧ BTSpin Q e o p a ∧ U' p := by
  obtain ⟨m,hm,nm,all⟩ := out
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨n,two⟩ := plus e e
  obtain ⟨q,en⟩ := plus e n
  obtain ⟨p,a,hp,_,_,pm,_,spin⟩ := bt_supply w two en hm nm
  exact ⟨p,a,hp,spin,all p hp pm⟩

/-- Distinct rational positions stay distinct away from a single
    positive count, the squared numerator of their difference. -/
theorem bv_separate (w : rw_marked Q e o f M D P)
    (hx : ZRational Q e o x) (hy : ZRational Q e o y) (ne : ¬ SameRow Q x y) :
    BVOutside Q e o (fun p => ∀ a, BVAt Q e o p x a → BVAt Q e o p y a → False) := by
  obtain ⟨z,xz⟩ := (an_group w).reversible.onto x y
  have nz : ¬ SameRow Q z o := fun zo => ne ((rc_add_zero w zo).mp xz)
  obtain ⟨d,u,hd,nd,hu,dz⟩ := zr_sub w hy hx xz
  obtain ⟨r,uu,_⟩ := am_total w (am_star_axis w (whole_real w hu)) u
  have nu := aq_live w dz nd nz
  refine ⟨r,whole_square w hu uu,aq_live w uu nu nu,?_⟩
  intro p hp pr a xa ya
  have blank := bv_diff w hp xa ya xz ((an_group w).reversible.toProbeSum.zero (ra_origin w) a).2
  exact pr (bv_square w hp (bv_blank w blank) hu dz hd uu)

#print axioms BVOutside
#print axioms bv_all
#print axioms bv_keep
#print axioms bv_join
#print axioms bv_map
#print axioms bv_witness
#print axioms bv_separate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
