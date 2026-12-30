import BTCube
import BTNext
import BTThree

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f h n p q : X}

/-- The rotation partitions all positive remainders into triples.
    Reading through the predecessor of p therefore makes p−1 a
    multiple of the third count. -/
theorem bt_length (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (hp : CountPrime Q e o p) (spin : BTSpin Q e o p h) :
    ∃ b, rc_count Q e o b ∧ CountDvd Q e o q b ∧ IntrinsicSum Q b e p := by
  obtain ⟨b,hb,be⟩ := (rc_cases hp.1).resolve_left hp.2.1
  have plus := (an_group w).reversible.toProbeSum.total
  have full : ∃ s, CountRead Q e o (rc_count Q e o) b b s := by
    refine rc_induct hb (fun t => ∃ s, CountRead Q e o (rc_count Q e o) t t s)
      (fun _ to' => ⟨o,count_read_start to' to' am_refl⟩) ?_
    rintro x y hx ⟨s,read⟩ xy
    obtain ⟨v,sy⟩ := plus s y
    exact ⟨v,count_read_next hx read xy (.inl ⟨rc_succ hx xy,xy,sy⟩)⟩
  obtain ⟨s,read⟩ := full
  have bound : ∀ x, Smaller Q e o x p → Within Q e o x b := by
    rintro x ⟨v,hv,nv,xv⟩
    obtain ⟨u,hu,uv⟩ := (rc_cases hv).resolve_left nv
    obtain ⟨_,xu⟩ := plus x u
    have eq := rc_injective w (defect_assoc w xu uv xv) be am_refl
    exact ⟨u,hu,(ag_rows w am_refl am_refl eq).mp xu⟩
  refine ⟨b,hb,bt_three (V:=fun x y => BTNext Q e o p h x y ∧ Smaller Q e o y p)
    w two en read (fun _ _ => count_move w) ?_ ?_,be⟩
  · intro x u y v _ _ xu left right
    exact bt_next w hp left.1 right.1 xu left.2 right.2
  rintro x ⟨hx,nx,xb,_⟩
  have xp := bh_then w xb ⟨e,count_one w,am_one_live w,be⟩
  obtain ⟨y,z,hy,hz,yp,zp,ny,nz,xy,xz,yz,left,mid,right⟩ := bt_cube w hp spin hx xp nx
  exact ⟨y,z,⟨hy,ny,bound y yp,hy⟩,⟨hz,nz,bound z zp,hz⟩,
    xy,xz,yz,⟨left,yp⟩,⟨mid,zp⟩,right,xp⟩

#print axioms bt_length
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
