import BDvCross
import BFsSum
import BSpLayer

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

/-- A first-sum estimate passes to the actual difference with the
    two original cutoffs met together. -/
theorem bdv_small (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (mid : BOData Q e o G) (dst : BOData Q e o H)
    (add : BGeAdd Q e o F G H) (left : BCrSmall Q e o F)
    (right : BCrSmall Q e o H) : BCrSmall Q e o G := by
  intro m hm nm
  obtain ⟨p,two⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨k,hk,pm⟩ := cd_mul w (rc_succ (count_one w) two) hm
  have nk := aq_live w pm (ri_two_live w two) nm
  obtain ⟨a,ha,early⟩ := left k hk nk
  obtain ⟨b,hb,late⟩ := right k hk nk
  obtain ⟨c,hc,after⟩ := bb_middle_after w ha hb
  refine ⟨c,hc,?_⟩
  intro n v y s hn nn cn read mv sq
  obtain ⟨an',bn,_⟩ := after n cn
  obtain ⟨x,first⟩ := bo_exists w src (rc_null am_refl) hn
  obtain ⟨z,last⟩ := bo_exists w dst (rc_null am_refl) hn
  obtain ⟨u,kx,_⟩ := am_total w (cd_axis w hk) x
  obtain ⟨r,kv,_⟩ := am_total w (cd_axis w hk) v
  obtain ⟨t,kz,_⟩ := am_total w (cd_axis w hk) z
  have xv := bpg_scan_add w src mid dst add n x v z hn first read last
  exact bb_middle_half w two hm pm (bo_signed w mid read) (count_mul w hn hn sq) mv kv
    (fun _ ss => bq_box_diff w (late n z t s hn nn bn last kz sq)
      (early n x u s hn nn an' first kx sq) (an_swap w (ag_distrib w xv kx kv kz)) ss)

/-- F and H need not pass at the same depth. Advance their actual
    difference to the earlier success, then descend the difference. -/
theorem bdv_back (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (mid : BOData Q e o G) (dst : BOData Q e o H)
    (add : BGeAdd Q e o F G H) (ij : Within Q e o i j)
    (later : BOFades Q e o F j) (first : BOFades Q e o H i) :
    BCrSmall Q e o G ∧ BExRecur Q e o G := by
  refine ⟨bdv_small w src mid dst add (bcr_descend w src later) (bcr_descend w dst first),?_⟩
  obtain ⟨V,path,thin⟩ := first
  obtain ⟨U,Y,left,steps,rel⟩ := bfs_sum w src mid add path
  obtain ⟨d,hd,id'⟩ := ij
  have tail := (bsp_split w src left hd id').mp later
  have top := bdv_cross w (bo_layer w src left).2 (bo_layer w mid steps).2
    (bo_layer w dst path).2 rel tail thin
  have down := steps (fun _ T => BOData Q e o T ∧ (BExRecur Q e o T → BExRecur Q e o G))
    (fun _ _ => ⟨mid,fun hit => hit⟩)
    (fun _ _ _ ih _ => ⟨bo_repeat_data w ih.1,fun hit => ih.2 (bex_back w ih.1 hit)⟩)
  exact down.2 top

#print axioms bdv_small
#print axioms bdv_back
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
