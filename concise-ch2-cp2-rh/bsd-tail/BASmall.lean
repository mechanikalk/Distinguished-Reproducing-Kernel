import BEReturn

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- One positive endpoint passes the upper test after just one pass.
    Later passes need not be inverted as limits. -/
def BASmall (Q : X → X → Prop) (e o : X) (F : X → X → Prop) (m : X) : Prop :=
  ∃ n v x s, rc_count Q e o n ∧ ¬ SameRow Q n o ∧
    BOTotal Q e o (BODiv Q e o F) n v ∧ am_mul Q e o m v x ∧
    am_mul Q e o n n s ∧ Within Q e o x s

theorem ba_small (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (unit : F e e) (nj : ¬ SameRow Q j o)
    (fade : BOFades Q e o F j) (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) :
    BASmall Q e o F m := by
  have first := bo_repeat_data w data
  obtain ⟨G,path,thin⟩ := fade
  refine bo_last path (fun i H => (¬ SameRow Q i o) → BOThin Q e o H → BASmall Q e o F m)
    (fun _ io ni _ => (ni io).elim) ?_ nj thin
  intro i _ H prev _ _ last
  refine bo_last prev (fun _ R => BOThin Q e o (BODiv Q e o R) → BASmall Q e o F m)
    ?_ ?_ last
  · intro _ _ small
    obtain ⟨b,hb,test⟩ := small m hm nm
    obtain ⟨n,bn⟩ := (an_group w).reversible.toProbeSum.total b e
    have hn := rc_succ hb bn
    have nz := roc_live w hb bn
    obtain ⟨v,total⟩ := (bo_sum_data w (bo_sum_data w first)).1 n hn nz
    obtain ⟨x,mv,_⟩ := am_total w (cd_axis w hm) v
    obtain ⟨s,_,nn⟩ := cd_mul w hn hn
    exact ⟨n,v,x,s,hn,nz,total,mv,nn,
      bk_upper w (test n v x s hn nz ⟨e,count_one w,bn⟩ total mv nn)⟩
  intro a b R short ab small
  have move : BORepeat Q e o (BODiv Q e o F) a (BODiv Q e o R) :=
    short (fun k S => BORepeat Q e o (BODiv Q e o F) k (BODiv Q e o S))
      (fun _ zo => bo_begin zo) (fun _ _ _ h step => bo_more h step)
  have src := (bo_layer w first move).2
  obtain ⟨u,neg⟩ := bk_sign w src (bk_cancel w src (bk_unit w unit (bo_more short ab)) small)
  obtain ⟨n,v,p,hn,nz,_,total,hp,_,vp⟩ := bk_earlier w first move neg
  obtain ⟨x,mv,_⟩ := am_total w (cd_axis w hm) v
  obtain ⟨r,hr,mp⟩ := cd_mul w hm hp
  obtain ⟨s,hs,nn⟩ := cd_mul w hn hn
  exact ⟨n,v,x,s,hn,nz,total,mv,nn,within_trans w
    ⟨r,hr,ag_distrib w vp mv mp (am_zero_right w (cd_axis w hm))⟩
    ⟨s,hs,((an_group w).reversible.toProbeSum.zero (ra_origin w) s).1⟩⟩

#print axioms BASmall
#print axioms ba_small
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
