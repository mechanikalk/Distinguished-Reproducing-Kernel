import BYzPickStart
import BYzSave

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

/-- At zero linear term the omission test may use any prime up to
    the endpoint. After the first bound, exclude the finite initial
    primes once more so that the cost of this omission fits in one
    copy at twice the requested precision. -/
theorem byz_pick (w : rw_marked Q e o f M D P)
    (hB : Whole Q e o B) (mask : BUMask Q e o o B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o o B h) i G)
    (pick : ∀ k, rc_count Q e o k → ¬ SameRow Q k o →
      ∀ t, rc_count Q e o t → ¬ SameRow Q t o →
        ∃ N, rc_count Q e o N ∧ ∀ n, rc_count Q e o n → ¬ SameRow Q n o →
          Within Q e o N n → BMvPick Q e o o B h i t e k n) : BOThin Q e o G := by
  have ho : Whole Q e o o := .inl (rc_null am_refl)
  have hh := ((bu_mask w ho hB).2 h mask).1
  have data := (bo_layer w (bu_reading w ho hB mask).1 path).2
  have grp := an_group w
  obtain ⟨d,s,t,hd,_,de,ht,nt,gap⟩ := bmv_gap w ho hB mask nh
  obtain ⟨u,two⟩ := grp.reversible.toProbeSum.total e e
  have hu := rc_succ (count_one w) two
  have nu := ri_two_live w two
  refine (be_after w).mpr ?_
  intro m hm nm
  obtain ⟨k,hk,um⟩ := cd_mul w hu hm
  have nk := aq_live w um nu nm
  obtain ⟨j,hj,sk⟩ := cd_mul w (rc_succ hd de) hk
  obtain ⟨q,hq,late⟩ := pick j hj (aq_live w sk (roc_live w hd de) nk) t ht nt
  obtain ⟨r,hr,all⟩ := byz_pick_start w hB mask path hd de gap hk sk hq late
  obtain ⟨T,hT,rate⟩ := byz_save w hB mask hr
  obtain ⟨l,hl,nl,cover⟩ := count_common_multiple w hT
  obtain ⟨v,hv,nv,exclude⟩ := bv_join w (bv_keep hh nh) (bv_keep hl nl)
  obtain ⟨N,hN,last⟩ := pick k hk nk v hv nv
  refine ⟨N,hN,?_⟩
  intro n x hn nn Nn orig
  obtain ⟨p,g,H,y,hp,pv,_,ph,right,obs,small⟩ := last n hn nn Nn
  obtain ⟨keep,miss⟩ := exclude p hp pv
  obtain ⟨z,hz,_,Tz⟩ := (bds_bound w (.inl hp.1) hT).resolve_right
    (fun lo => miss (cover p hp.1 hp.2.1 lo))
  obtain ⟨a,pa,ha,_,out,rel⟩ := bmv_filter w ho hB mask path hp keep ph right
  obtain ⟨c,d',j',hc,box,ce,rd,save⟩ := rate p a hp keep ⟨z,hz,Tz⟩ pa
  obtain ⟨b,yb⟩ := grp.reversible.onto y x
  have diff := byz_shift w data out hp ha rel hc box ce hr rd save hk hn nn
    (fun l t hl _ => all l t hl) orig obs yb
  have both := be_add w hk (count_one w) (count_one w) small diff yb two
  exact be_reduce w hu nu hm (count_one w) hn (bo_signed w (bo_sum_data w data) orig)
    um (am_one_right w (cd_axis w hu)) both

#print axioms byz_pick
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
