import BYzSquareSide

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
variable {L : X}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- The off-diagonal answers are in bijection with the positive
    residues below p. This part of the count is independent of t. -/
theorem byz_sq_off (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (two : IntrinsicSum Q e e u) (odd : ¬ CountDvd Q e o p u)
    (sq : am_mul Q e o p p m) (ht : rc_count Q e o t)
    (tab : BCvTable Q e o p m C (BYzDiff Q e o p t))
    (read : CountRead Q e o (fun i => C i ∧ ¬ BYzSqDiag Q e o p i) m a b) :
    IntrinsicSum Q a e p := by
  have grid := bq_grid w hp.1 hp.2.1 sq
  obtain ⟨n,hn,np⟩ := (rc_cases hp.1).resolve_left hp.2.1
  obtain ⟨_,full⟩ := bcv_full w hn
  let pair := fun i d => rc_count Q e o d ∧ ¬ SameRow Q d o ∧ Smaller Q e o d p ∧
    ∃ y z, BQCell Q e o p i y z ∧ BYzSqGap Q e o p y z d
  suffices same : SameRow Q a n from (ag_rows w (am_rev same) am_refl am_refl).mp np
  refine count_bound_antisymm w (bcv_inject (R:=pair) w read full ?_ ?_)
    (bcv_inject (R:=fun d i => pair i d) w full read ?_ ?_)
  · rintro i ⟨hi,ni,im,_,off⟩
    obtain ⟨y,z,hy,hz,yp,zp,cell,_⟩ := grid.1 i hi ni im
    obtain ⟨d,hd,nd,dp,gap⟩ := byz_sq_label w hp hy hz yp zp
      (fun yz => off ⟨y,z,cell,yz⟩)
    have dn : Within Q e o d n := by
      obtain ⟨r,hr,nr,dr⟩ := dp
      exact bqh_back w np ⟨r,hr,dr⟩ (fun eq => read_no_back w ⟨r,hr,nr,dr⟩
        ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev eq)⟩)
    exact ⟨d,hd,nd,dn,fun _ _ => am_refl,hd,nd,dp,y,z,cell,gap⟩
  · rintro i j d r ⟨hi,ni,im,ci,_⟩ ⟨hj,nj,jm,cj,_⟩
      ⟨hd,nd,dp,y,z,cell,gap⟩ ⟨_,_,_,v,s,other,x,sx,xr⟩ dr
    obtain ⟨hy,hz,yp,zp⟩ := bcv_limits w hp sq hi ni im cell
    obtain ⟨hv,hs,vp,sp⟩ := bcv_limits w hp sq hj nj jm other
    obtain ⟨yv,zs⟩ := byz_sq_unique w hp two odd hd nd dp hy hz yp zp hv hs vp sp
      gap ⟨x,sx,bv_at_move w xr am_refl (am_rev dr)⟩
      ((tab i y z hi ni im cell).mp ci) ((tab j v s hj nj jm other).mp cj)
    obtain ⟨_,_,_,_,_,index⟩ := grid.2 y z hy hz yp zp
    exact am_trans (am_rev (index i y z am_refl am_refl cell)) (index j v s yv zs other)
  · rintro d ⟨hd,nd,dn,_⟩
    have dp := bh_then w dn ⟨e,count_one w,am_one_live w,np⟩
    obtain ⟨y,z,hy,hz,yp,zp,ne,gap,hit⟩ := byz_sq_make w hp two odd ht hd nd dp
    obtain ⟨i,hi,ni,im,cell,_⟩ := grid.2 y z hy hz yp zp
    refine ⟨i,hi,ni,im,?_,hd,nd,dp,y,z,cell,gap⟩
    intro v iv
    obtain ⟨l,li,div⟩ := cell
    obtain ⟨h,hh,ih⟩ := im
    have vv : BQCell Q e o p v y z := ⟨l,(ag_rows w am_refl am_refl iv).mp li,div⟩
    exact ⟨(tab v y z (count_move w hi iv) (fun vo => ni (am_trans iv vo))
      ⟨h,hh,(ag_rows w iv am_refl am_refl).mp ih⟩ vv).mpr hit,
      fun diag => ne ((byz_sq_diag_iff w hp vv).mp diag)⟩
  rintro d r i j _ _ ⟨hd,_,dp,y,z,cell,x,zx,xd⟩ ⟨hr,_,rp,v,s,other,l,sl,lr⟩ ij
  obtain ⟨yv,zs⟩ := bq_cell_unique w hp.1 cell other ij
  have xl := (an_group w).cancel ((ag_rows w zs am_refl am_refl).mp zx) sl yv
  exact bv_unique w hp hd hr dp rp (bv_at_move w xd xl am_refl) lr

#print axioms byz_sq_off

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
