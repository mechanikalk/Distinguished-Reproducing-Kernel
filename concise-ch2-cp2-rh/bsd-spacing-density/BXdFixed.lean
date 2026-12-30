import BXdSome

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
variable {E₀ : X → Prop}

/-- Every single nontrivial dense period suffices on its own. Uniformity
    in the other direction applies even outside that range of periods. -/
theorem bxd_fixed (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (ne : ¬ SameRow Q t e)
    (base : BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o t m) (dense : BXdDense Q e o t m) :
    BOThin Q e o (BODiv Q e o F) ↔
      BOThin Q e o (BDsPass Q e o (BSpRough Q e o t (BAOnes Q e)) F) := by
  have plus := (an_group w).reversible.toProbeSum.total
  have out := bds_data w (bsp_rough_data w (ba_ones w) ht nt) data
  constructor
  · intro thin
    refine (be_after w).mpr ?_
    intro k hk nk
    obtain ⟨hm,nm⟩ := bge_scan w ht nt base
    obtain ⟨j,hj,tk⟩ := cd_mul w ht hk
    obtain ⟨x,_,mj⟩ := cd_mul w hm hj
    obtain ⟨b,hb,tail⟩ := bxd_all w data thin j hj (aq_live w tk nt nk)
    refine ⟨b,hb,?_⟩
    intro n v hn nn bn hit
    have hv := bo_signed w (bo_sum_data w out) hit
    have bound := tail n t m x v hn nn bn ht nt base mj hit
    exact be_reduce w ht nt hk (count_one w) hn hv tk (am_one_right w (cd_axis w ht))
      (be_shrink w hm nm hj ht hn hv mj bound)
  intro thin
  refine bxd_reverse w data ?_
  intro k hk nk
  obtain ⟨b,hb,tail⟩ := (be_after w).mp thin k hk nk
  obtain ⟨d,bt⟩ := plus b t
  refine ⟨d,count_add w hb ht bt,?_⟩
  intro n hn nn dn
  obtain ⟨v,hit⟩ := (bo_sum_data w (bo_sum_data w out)).1 n hn nn
  exact ⟨t,m,v,ht,nt,ne,within_trans w ⟨b,hb,an_swap w bt⟩ dn,base,dense,hit,
    tail n v hn nn (within_trans w ⟨t,ht,bt⟩ dn) hit⟩

/-- Recover the original fading predicate at the successor of the
    specified path. The moving test contains neither rank predicate. -/
theorem bxd_layer (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (path : BORepeat Q e o F i G) (ij : IntrinsicSum Q i e j) :
    (BOFades Q e o F j ↔ BXdAll Q e o G) ∧
    (BOFades Q e o F j ↔ BXdSome Q e o G) := by
  have next := bfs_thin w data (bo_more path ij)
  have src := (bo_layer w data path).2
  have fwd := fun fades => bxd_all w src (next.mp fades)
  have back := fun some => next.mpr (bxd_reverse w src some)
  exact ⟨⟨fwd,fun all => back (bxd_some w src all)⟩,⟨fun fades => bxd_some w src (fwd fades),back⟩⟩

#print axioms bxd_fixed
#print axioms bxd_layer
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
