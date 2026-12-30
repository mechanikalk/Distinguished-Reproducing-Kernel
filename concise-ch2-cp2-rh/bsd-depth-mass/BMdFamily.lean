import BMdCover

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

/-- Clear the original mask and primes through 2(E²+1) once.
    The same comparison then applies to every pass through E. -/
theorem bmd_family (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o) (hb : rc_count Q e o b)
    (nb : ¬ SameRow Q b o) (hE : rc_count Q e o E) :
    ∃ N, rc_count Q e o N ∧ ¬ SameRow Q N o ∧
      ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G → Within Q e o i E →
        BMagCover Q e o N (BSmSize Q e o G) ∧
        BMagCover Q e o N (BSmSize Q e o (BSpRough Q e o b G)) := by
  have grp := (an_group w).reversible.toProbeSum
  obtain ⟨u,hu,EE⟩ := cd_mul w hE hE
  obtain ⟨v,uv⟩ := grp.total u e
  obtain ⟨z,vz⟩ := grp.total v v
  have hv := rc_succ hu uv
  obtain ⟨r₁,hr₁,nr₁,all⟩ := count_common_multiple w (count_add w hv hv vz)
  obtain ⟨g,hg,bg⟩ := cd_mul w hb hr₁
  have ng := aq_live w bg nb nr₁
  obtain ⟨hh,_,_⟩ := (bu_mask w hA hB).2 h mask
  obtain ⟨t,ht,ht'⟩ := cd_mul w hh hg
  obtain ⟨s,ts⟩ := grp.total t e
  obtain ⟨N,ss⟩ := grp.total s s
  obtain ⟨r,two⟩ := grp.total e e
  have hs := rc_succ ht ts
  refine ⟨N,count_add w hs hs ss,
    aq_live w ((ri_double w two).mpr ss) (ri_two_live w two) (roc_live w ht ts),?_⟩
  intro i G path iE
  have hi := (bo_layer w (bu_reading w hA hB mask).1 path).1
  obtain ⟨J,_,ii⟩ := cd_mul w hi hi
  obtain ⟨d,jd⟩ := grp.total J e
  obtain ⟨l,dl⟩ := grp.total d d
  have dv := bds_harmonic_add w (be_both w hi hE iE ii EE) (bo_inside w) jd uv
  have lz := bds_harmonic_add w dv dv dl vz
  have gt : CountDvd Q e o g t := ⟨h,hh,aq_comm w ht' (cd_axis w hg)⟩
  have bt := cd_trans w (show CountDvd Q e o b g from ⟨r₁,hr₁,bg⟩) gt
  have cover : ∀ p, CountPrime Q e o p → Within Q e o p l → CountDvd Q e o p t := by
    intro p hp pl
    exact cd_trans w (all p hp.1 hp.2.1 (within_trans w pl lz))
      (cd_trans w ⟨b,hb,aq_comm w bg (cd_axis w hr₁)⟩ gt)
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have nt := aq_live w ht' nh ng
  refine ⟨bmd_cover w hA hB mask path ii jd dl ht nt ⟨g,hg,ht'⟩ cover data
    (fun _ _ _ hit => hit) ts ss,bmd_cover w hA hB mask path ii jd dl ht nt ⟨g,hg,ht'⟩
      cover (bsp_rough_data w data hb nb) ?_ ts ss⟩
  exact fun _ _ ok hit => .inr ⟨fun p hp pn pb => ok p hp pn (cd_trans w pb bt),hit⟩

#print axioms bmd_family
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
