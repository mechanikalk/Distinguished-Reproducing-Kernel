import HMReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f h : X}
variable {α : Type} {I : α → Prop} {ι ν : α}
variable {F : (α → X → Prop) → X → Prop}
variable {A : X → X → (α → X) → (α → X) → Prop}
variable {R : (α → X) → (α → X) → Prop}
variable {U V Y Z N : (X × (α → X)) × (X × (α → X))}

/-- Reverse the pairing to transfer membership in the determined family
    to an observed state giving the same readings. -/
theorem hn_shared_core (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (seed : HOSpace Q e o F R N) (seen : HOSpace Q e o F R U)
    (core : HMCore Q e o F R N Y)
    (agree : ∀ B, HOSpace Q e o F R B → HMSame Q e o F U Y B) :
    HMCore Q e o F R N U := by
  refine (hm_determined w idx seed).mpr ⟨seen,?_⟩
  intro B C rb rc tests x z bu cu
  obtain ⟨_,ub⟩ := ht_pair_total w idx (ho_valid seen) (ho_valid rb)
  obtain ⟨_,uc⟩ := ht_pair_total w idx (ho_valid seen) (ho_valid rc)
  obtain ⟨_,yb⟩ := ht_pair_total w idx (ho_valid core.1) (ho_valid rb)
  obtain ⟨_,yc⟩ := ht_pair_total w idx (ho_valid core.1) (ho_valid rc)
  obtain ⟨_,by'⟩ := ht_pair_total w idx (ho_valid rb) (ho_valid core.1)
  obtain ⟨_,cy⟩ := ht_pair_total w idx (ho_valid rc) (ho_valid core.1)
  have bc := ((hm_determined w idx seed).mp core).2 B C rb rc tests _ _ by' cy
  have eq := am_star_congr w (ht_pair_star w idx by' yb) (ht_pair_star w idx cy yc) bc
  exact am_star_congr w (ht_pair_star w idx ub bu) (ht_pair_star w idx uc cu)
    (am_trans (agree B rb _ _ ub yb) (am_trans eq (am_rev (agree C rc _ _ uc yc))))

/-- The output determines every input reading at a nonzero eigenvalue.
    Both states and their original action therefore survive the restriction. -/
theorem hn_shared_output (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (seed : HOSpace Q e o F R N) (nh : ¬ SameRow Q h o)
    (ev : HKEigen Q e o F R h U V)
    (kept : HMEigen Q e o F R (HMCore Q e o F R N) h Y Z)
    (same : HKSame Q e o I V Z) :
    HMEigen Q e o F R (HMCore Q e o F R N) h U V := by
  have full := hm_full w idx kept
  have output := hn_shared_core w idx seed ev.1.2.1 kept.1.2.1
    (fun _ _ _ _ vb zb => hk_pair_change w idx same vb zb)
  refine ⟨⟨hn_shared_core w idx seed ev.1.1 kept.1.1 ?_,output,ev.1⟩,ev.2.1,
    fun B rb => ev.2.2 B rb.1⟩
  intro B rb x y ub yb
  obtain ⟨_,vb⟩ := ht_pair_total w idx (ho_valid ev.1.2.1) (ho_valid rb)
  obtain ⟨_,zb⟩ := ht_pair_total w idx (ho_valid full.1.2.1) (ho_valid rb)
  exact (am_cancel w nh (ev.2.2 B rb _ _ ub vb) (full.2.2 B rb _ _ yb zb)).mpr
    (hk_pair_change w idx same vb zb)

/-- Retain the comparison of output rows when normalizing a visible
    eigenpair to an actual input and discrepancy table. -/
theorem hn_presentation (w : rw_marked Q e o f M D P)
    (ready : HKReady Q e o I F ι A) (mid : I ν) (vis : HKVisible Q e o I ν U)
    (ev : HKEigen Q e o F (A o o) h U V) :
    ∃ φ ρ, A o o φ ρ ∧ HKAxis Q e I φ ∧ ¬ SameRow Q (φ ν) o ∧
      HKSame Q e o I V ((h,φ),(e,ρ)) ∧
      HTEigen Q e o F (A o o) h ((e,φ),U.2) ((h,φ),(e,ρ)) := by
  have idx := ready.1
  obtain ⟨_,_,head,fill,spike,_⟩ := id ready
  have seen := ev.1.1.1
  obtain ⟨φ,ρ,mem,all,forth⟩ := hk_supply (Z:=U.1) w idx fill seen.1 (hk_start w idx head spike seen)
  have live : ¬ SameRow Q (φ ν) o :=
    fun blank => vis.2 (am_move w (all ν mid) am_refl am_refl blank)
  have orig := ht_original (R:=A o o) w idx mem
  have alt : HOAction Q e o F (A o o) U (V.1,(e,ρ)) :=
    ⟨ev.1.1,⟨ev.1.2.1.1,(ho_ends w idx orig).2⟩,forth,ev.1.2.2.2⟩
  have resp := (hk_unique w idx (hk_total w ready) ev.1 alt).2
  obtain ⟨full,_,real⟩ := hk_full w idx ev
  have rh := am_star_axis w real
  obtain ⟨a,ha,_⟩ := am_total w rh U.1.1
  obtain ⟨b,hb,_⟩ := am_total w rh U.2.1
  have coord := (hk_vector w idx ev ha hb).1
  have same : HKSame Q e o I V ((h,φ),(e,ρ)) := by
    refine ⟨?_,resp⟩
    intro j hj x y vx hy
    exact coord j hj _ _ vx (am_compose w ha (all j hj) hy)
  have inrow : HKSame Q e o I U ((e,φ),U.2) := by
    refine ⟨?_,fun _ _ _ _ a b => am_congr w a b am_refl am_refl⟩
    intro j hj x y ux ey
    exact am_trans (am_congr w ux (all j hj) am_refl am_refl)
      (am_congr w am_one_left ey am_refl am_refl)
  have back := (hk_replace w idx full.1 ⟨rh,am_unit⟩ same).2
  refine ⟨φ,ρ,mem,fun j hj => vis.1 j hj _ (all j hj),live,same,⟨orig,back⟩,
    ht_live (B:=U.2) w idx ⟨ν,mid,live⟩ back.1,?_⟩
  intro Y ry x y sy ty
  obtain ⟨u,uy⟩ := ht_pair_total w idx (ho_valid ev.1.1) ry
  obtain ⟨v,vy⟩ := ht_pair_total w idx (ho_valid ev.1.2.1) ry
  exact am_move w (full.2.2 Y ry _ _ uy vy) am_refl
    (hk_pair_change w idx inrow uy sy) (hk_pair_change w idx same vy ty)

#print axioms hn_shared_core
#print axioms hn_shared_output
#print axioms hn_presentation
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
