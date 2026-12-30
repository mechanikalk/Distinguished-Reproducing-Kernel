import BJtReturn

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


/-- Choose the exceptional primes from the earlier list and layer alone.
    At a remaining prime every unmarked cell of a point gives the same
    next jump and loses its own position in the sum. -/
theorem bqt_jump (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (list : BVList Q e o A B i F) :
    BVOutside Q e o (fun p => ∀ x y t, BUPoint Q e o A B x y → BVCell Q e o p x y t →
      ¬ BVMarked Q e o p F t → BPyStep Q e o A B p F G x y) := by
  refine bv_map (bsp_marked w hA hB mask nh path list) ?_
  rintro p hp ⟨_,m,a,s,v,_,_,_,pp,read,gv,av,_⟩ x y t pt cell miss
  obtain ⟨r,c,⟨n,nt,div⟩,rp,cp,_,_⟩ := id cell
  obtain ⟨j,hj,nj,⟨d,hd,jd⟩,_,single⟩ :=
    (bq_grid w hp.1 hp.2.1 pp).2 r c div.2.1 div.1 rp cp
  have jt := single t r c am_refl am_refl ⟨n,nt,div⟩
  have seen : BQSeen Q e o (BVLeft Q e o A B p F) m t :=
    ⟨count_move w hj jt,fun to' => nj (am_trans jt to'),
      ⟨d,hd,(ag_rows w jt am_refl am_refl).mp jd⟩,bv_hit w hA hB hp pt cell,miss⟩
  obtain ⟨b,u,rest,be,ut⟩ := ba_take w read (fun _ _ => bv_left_move w) seen
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have unit := bk_unit w (bu_start am_refl am_refl) path
  obtain ⟨z,vz⟩ := (an_group w).reversible.toProbeSum.total v e
  have gz := bo_prime_step w data unit hp gv vz
  exact ⟨a,s,b,u,t,v,z,⟨m,pp,read⟩,⟨m,pp,bv_scan rest (bv_cut w hp pp cell)⟩,cell,be,ut,
    (bgd_jump w data hp gv).mpr am_refl,(bgd_jump w (bo_repeat_data w data) hp gz).mpr am_refl,
    av,az_rotate w be (an_swap w vz) av,vz⟩

#print axioms bqt_jump
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
