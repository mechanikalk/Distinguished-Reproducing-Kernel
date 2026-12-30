import BYoJoint
import BCvRoom
import BCvFirst
import BMvCells
import BTThree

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

/-- The fixed selection leaves at least one affine hit outside a finite
    prime exclusion. Read its coordinates from the surviving scan. -/
theorem byp_room (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (pick : BVPick Q e o A B i C F) :
    BVOutside Q e o (fun p => ∃ m a s t x y, am_mul Q e o p p m ∧
      CountRead Q e o (BVLeft Q e o A B p F) m a s ∧ BVCell Q e o p x y t ∧
      BQSeen Q e o (BVLeft Q e o A B p F) m t) := by
  have hh := ((bu_mask w hA hB).2 h mask).1
  have data := (bu_reading w hA hB mask).1
  obtain ⟨G,path,steps⟩ := bpy_steps w hA hB mask nh pick
  have hi := (bo_layer w data path).1
  obtain ⟨d,u,hd,_,du,save⟩ := bcv_saving w hA hB mask nh
  have room := bcv_room w data hd du save hi
  refine bv_map (bv_join w steps (bv_join w (bv_keep hh nh) room)) ?_
  rintro p hp ⟨run,keep,b,r,_,br,ri,box⟩
  obtain ⟨a,pa⟩ := data.1 p hp.1 hp.2.1
  obtain ⟨c,s,k,⟨m,pp,scan⟩,ci,ka⟩ := bmv_trace w hA hB mask hp keep run pa
  rcases bt_pick w scan with co|⟨t,ht,nt,tm,hit⟩
  · have ik := (rc_add_zero w co).mp (an_swap w ci)
    have ia := (ag_rows w (am_rev ik) am_refl am_refl).mp ka
    obtain ⟨v,bi⟩ := (an_group w).reversible.toProbeSum.total b i
    exact (read_no_back w ⟨e,count_one w,am_one_live w,bp_swap w br ri bi⟩
      (bds_harmonic_add w (bo_inside w) (bk_upper w (box a pa)) ia (an_swap w bi))).elim
  obtain ⟨x,y,_,_,xp,yp,cell,_⟩ := (bq_grid w hp.1 hp.2.1 pp).1 t ht nt tm
  exact ⟨m,c,s,t,x,y,pp,scan,
    ⟨x,y,cell,xp,yp,bv_equal w hp am_refl,bv_equal w hp am_refl⟩,ht,nt,tm,hit⟩

#print axioms byp_room
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
