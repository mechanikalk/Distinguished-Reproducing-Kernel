import BViReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f A B E J h g p t n x : X}

/-- The same cell and the same signed error witness the hit after renaming
    the two equation rows. -/
theorem bgd_coeff_hit (w : rw_marked Q e o f M D P)
    (ae : SameRow Q A E) (bj : SameRow Q B J)
    (hit : BUHit Q e o A B p t) : BUHit Q e o E J p t := by
  obtain ⟨u,v,z,r,cell,⟨a,b,c,d,l,cube,au,ab,cb,vv,lz⟩,zz,pr⟩ := hit
  exact ⟨u,v,z,r,cell,⟨a,b,c,d,l,cube,am_move w au ae am_refl am_refl,ab,
    (ag_rows w am_refl bj am_refl).mp cb,vv,lz⟩,zz,pr⟩

/-- Transport every local read inside the original product, including
    its misses and the mask test. The power recurrence is unchanged. -/
theorem bgd_coeff_move (w : rw_marked Q e o f M D P)
    (ae : SameRow Q A E) (bj : SameRow Q B J) (hg : SameRow Q h g)
    (prod : BUCoeff Q e o A B h n x) : BUCoeff Q e o E J g n x := by
  refine prod (BUCoeff Q e o E J g) (fun _ _ ie ye => bu_start ie ye) ?_
  intro p k d a i u v y block loc prev uv
  refine bu_push block ?_ prev uv
  rcases loc with ⟨ph,uo⟩|⟨keep,N,z,r,⟨m,c,s,pp,read,ce⟩,nz,path⟩
  · exact .inl ⟨cd_move w ph am_refl hg,uo⟩
  refine .inr ⟨fun pg => keep (cd_move w pg am_refl (am_rev hg)),
    N,z,r,⟨m,c,s,pp,bv_scan read ?_,ce⟩,nz,path⟩
  exact fun _ => ⟨bgd_coeff_hit w ae bj,bgd_coeff_hit w (am_rev ae) (am_rev bj)⟩

/-- Equivalent equation rows force equivalent masks and identical
    coefficient predicates at every input and output. -/
theorem bgd_coeff (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (ae : SameRow Q A E) (bj : SameRow Q B J)
    (mask : BUMask Q e o A B h) (other : BUMask Q e o E J g) :
    SameRow Q h g ∧ ∀ n x, BUCoeff Q e o A B h n x ↔ BUCoeff Q e o E J g n x := by
  have hg : SameRow Q h g := by
    refine ((bu_mask w hA hB).2 h mask).2.2 g ?_
    obtain ⟨n,q,j,k,c,b,a,y,u,l,r,two,en,nn,cube,⟨d,ee,ed⟩,bb,rest⟩ := other
    exact ⟨n,q,j,k,c,b,a,y,u,l,r,two,en,nn,cube,
      ⟨d,am_move w ee (am_rev ae) (am_rev ae) am_refl,
        am_move w ed (am_rev ae) am_refl am_refl⟩,
      am_move w bb (am_rev bj) (am_rev bj) am_refl,rest⟩
  exact ⟨hg,fun _ _ => ⟨bgd_coeff_move w ae bj hg,
    bgd_coeff_move w (am_rev ae) (am_rev bj) (am_rev hg)⟩⟩

#print axioms bgd_coeff_hit
#print axioms bgd_coeff_move
#print axioms bgd_coeff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
