import BXzGridAt

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d p r x y : X}
variable {A B E J : X}

/-- Off the prime support of r, the square and cube coordinates
    identify the two complete affine scans. Both counts then add one. -/
theorem bxz_grid (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hE : Whole Q e o E) (hJ : Whole Q e o J)
    (ch : BXzScale Q e o A B E J r a b c d) (hr : rc_count Q e o r)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p r)
    (left : BUCount Q e o A B p x) (right : BUCount Q e o E J p y) : SameRow Q x y := by
  obtain ⟨m,k,_,pp,first,kx⟩ := left
  obtain ⟨n,l,_,sq,last,ly⟩ := right
  have old := bq_grid w hp.1 hp.2.1 pp
  have new := bq_grid w hp.1 hp.2.1 sq
  obtain ⟨_,_,rr,ra,_,bb,_⟩ := id ch
  have ha := count_mul w hr hr rr
  have hb := count_mul w hr ha ra
  have hd := count_mul w hb hb bb
  have pa : ¬ CountDvd Q e o p a := fun hit => keep ((bhc_square w hp hr rr).mp hit)
  have pb : ¬ CountDvd Q e o p b := fun hit =>
    pa ((count_euclid w hp hr ha ra hit).resolve_left keep)
  have pd : ¬ CountDvd Q e o p d := fun hit => pb ((bhc_square w hp hb bb).mp hit)
  have pe : ¬ CountDvd Q e o p e := fun hit => bsp_avoid_unit w e p hp hit hit
  let link := fun i j => ∃ s t u v, rc_count Q e o s ∧ rc_count Q e o t ∧
    Smaller Q e o s p ∧ Smaller Q e o t p ∧ BQCell Q e o p i s t ∧
    am_mul Q e o a s u ∧ am_mul Q e o b t v ∧ BVCell Q e o p u v j
  have kl : Within Q e o k l := by
    refine bcv_inject (R:=link) w first last ?_ ?_
    · rintro i ⟨hi,ni,im,hit⟩
      obtain ⟨s,t,hs,ht,sp,tp,cell,_⟩ := old.1 i hi ni im
      obtain ⟨u,hu,asu⟩ := cd_mul w ha hs
      obtain ⟨v,hv,btv⟩ := cd_mul w hb ht
      obtain ⟨g,hg,gp,ug⟩ := bv_reduce w hp (count_one w) pe (.inl hu) am_one_left
      obtain ⟨q,hq,qp,vq⟩ := bv_reduce w hp (count_one w) pe (.inl hv) am_one_left
      obtain ⟨j,hj,nj,jn,pos,_⟩ := new.2 g q hg hq gp qp
      have image : BVCell Q e o p u v j := ⟨g,q,pos,gp,qp,ug,vq⟩
      have yes := (bxz_grid_hit w hA hB hE hJ ch hp hd pd hs ht sp tp cell asu btv image).mp hit
      exact ⟨j,hj,nj,jn,fun _ jt => bu_hit_move w yes am_refl jt,
        s,t,u,v,hs,ht,sp,tp,cell,asu,btv,image⟩
    rintro i j g q _ _ ⟨s,t,u,v,hs,ht,sp,tp,cell,asu,btv,x₁,y₁,pos,_,_,ux,vy⟩
      ⟨r₁,r₂,u₁,v₁,h₁,h₂,p₁,p₂,other,ar,br,x₂,y₂,alt,_,_,ux',vy'⟩ gq
    obtain ⟨xx,yy⟩ := bq_cell_unique w hp.1 pos alt gq
    have sr := bxz_grid_cancel w hp ha pa hs h₁ sp p₁ asu ar ux ux' xx
    have tr := bxz_grid_cancel w hp hb pb ht h₂ tp p₂ btv br vy vy' yy
    obtain ⟨_,_,_,_,_,single⟩ := old.2 s t hs ht sp tp
    exact am_trans (am_rev (single i s t am_refl am_refl cell)) (single j r₁ r₂ sr tr other)
  have lk : Within Q e o l k := by
    refine bcv_inject (R:=fun j i => link i j) w last first ?_ ?_
    · rintro j ⟨hj,nj,jn,hit⟩
      obtain ⟨g,q,hg,hq,gp,qp,pos,_⟩ := new.1 j hj nj jn
      obtain ⟨s,u,hs,sp,asu,ug⟩ := bxz_grid_pre w hp ha pa hg
      obtain ⟨t,v,ht,tp,btv,vq⟩ := bxz_grid_pre w hp hb pb hq
      obtain ⟨i,hi,ni,im,cell,_⟩ := old.2 s t hs ht sp tp
      have image : BVCell Q e o p u v j := ⟨g,q,pos,gp,qp,ug,vq⟩
      have yes := (bxz_grid_hit w hA hB hE hJ ch hp hd pd hs ht sp tp cell asu btv image).mpr hit
      exact ⟨i,hi,ni,im,fun _ it => bu_hit_move w yes am_refl it,
        s,t,u,v,hs,ht,sp,tp,cell,asu,btv,image⟩
    rintro i j g q _ _ ⟨s,t,u,v,_,_,_,_,cell,asu,btv,image⟩
      ⟨r₁,r₂,u₁,v₁,_,_,_,_,other,ar,br,alt⟩ gq
    obtain ⟨sr,tr⟩ := bq_cell_unique w hp.1 cell other gq
    exact bv_cell_same w hp sq (bv_cell_move w image (am_congr w asu ar am_refl sr)
      (am_congr w btv br am_refl tr) am_refl) alt
  exact (an_group w).single ((ag_rows w (count_bound_antisymm w kl lk) am_refl am_refl).mp kx) ly

#print axioms bxz_grid
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
