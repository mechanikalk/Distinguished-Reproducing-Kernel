import BYzSquareUnique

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

/-- The diagonal is tested on the very same two coordinates. -/
def BYzSqDiag (Q : X → X → Prop) (e o p i : X) : Prop :=
  ∃ y z, BQCell Q e o p i y z ∧ SameRow Q y z

theorem byz_sq_diag_iff (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (cell : BQCell Q e o p i y z) :
    BYzSqDiag Q e o p i ↔ SameRow Q y z := by
  refine ⟨?_,fun yz => ⟨y,z,cell,yz⟩⟩
  rintro ⟨x,v,other,xv⟩
  obtain ⟨yx,zv⟩ := bq_cell_unique w hp.1 cell other am_refl
  exact am_trans yx (am_trans xv (am_rev zv))

theorem byz_sq_diagonal (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (sq : am_mul Q e o p p m) (ht : rc_count Q e o t) (tp : Smaller Q e o t p)
    (tab : BCvTable Q e o p m C (BYzDiff Q e o p t))
    (read : CountRead Q e o (fun i => C i ∧ BYzSqDiag Q e o p i) m a b) :
    (SameRow Q t o → SameRow Q a p) ∧ (¬ SameRow Q t o → SameRow Q a o) := by
  have grid := bq_grid w hp.1 hp.2.1 sq
  have grp := an_group w
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  constructor
  · intro to'
    let pair := fun i j => ∃ y z, BQCell Q e o p i y z ∧ SameRow Q y z ∧ IntrinsicSum Q y e j
    obtain ⟨_,full⟩ := bcv_full w hp.1
    refine count_bound_antisymm w (bcv_inject (R:=pair) w read full ?_ ?_)
      (bcv_inject (R:=fun j i => pair i j) w full read ?_ ?_)
    · rintro i ⟨hi,ni,im,_,y,z,cell,yz⟩
      obtain ⟨hy,_,yp,_⟩ := bcv_limits w hp sq hi ni im cell
      obtain ⟨j,yj⟩ := grp.reversible.toProbeSum.total y e
      exact ⟨j,rc_succ hy yj,roc_live w hy yj,bcv_less w yp yj,fun _ _ => am_refl,
        y,z,cell,yz,yj⟩
    · rintro i j x v ⟨hi,ni,im,_⟩ _ ⟨y,z,cell,yz,yx⟩ ⟨r,s,other,rs,rv⟩ xv
      obtain ⟨hy,hz,yp,zp⟩ := bcv_limits w hp sq hi ni im cell
      obtain ⟨_,_,_,_,_,index⟩ := grid.2 y z hy hz yp zp
      have yr := rc_injective w yx rv xv
      exact am_trans (am_rev (index i y z am_refl am_refl cell))
        (index j r s yr (am_trans (am_rev yz) (am_trans yr rs)) other)
    · rintro j ⟨hj,nj,jp,_⟩
      obtain ⟨y,hy,yj⟩ := (rc_cases hj).resolve_left nj
      have yp := bh_up w ⟨e,count_one w,am_one_live w,yj⟩ jp
      obtain ⟨i,hi,ni,im,cell,_⟩ := grid.2 y y hy hy yp yp
      refine ⟨i,hi,ni,im,?_,y,y,cell,am_refl,yj⟩
      intro v iv
      obtain ⟨l,li,div⟩ := cell
      obtain ⟨h,hh,ih⟩ := im
      have vv : BQCell Q e o p v y y := ⟨l,(ag_rows w am_refl am_refl iv).mp li,div⟩
      obtain ⟨q,_,yy⟩ := cd_mul w hy hy
      exact ⟨(tab v y y (count_move w hi iv) (fun vo => ni (am_trans iv vo))
        ⟨h,hh,(ag_rows w iv am_refl am_refl).mp ih⟩ vv).mpr
        ⟨q,q,q,yy,yy,(rc_add_zero w to').mpr am_refl,bv_equal w hp am_refl⟩,
        y,y,vv,am_refl⟩
    rintro i j x v _ _ ⟨y,z,cell,_,yi⟩ ⟨r,s,other,_,rj⟩ xv
    have yr := (bq_cell_unique w hp.1 cell other xv).1
    exact grp.single ((ag_rows w yr am_refl am_refl).mp yi) rj
  intro nt
  refine bqp_empty w read ?_
  rintro i ⟨hi,ni,im,seen,y,z,cell,yz⟩
  obtain ⟨a',b',c',yy,zz,bt,ac⟩ := (tab i y z hi ni im cell).mp seen
  have bc := bv_at_move w ac (am_congr w yy zz yz yz) am_refl
  have ot := bv_diff w hp (bv_equal w hp am_refl) bc (zero b').2 bt
  exact nt (bv_unique w hp ht (rc_null am_refl) tp ⟨p,hp.1,hp.2.1,(zero p).1⟩
    ot (bv_equal w hp am_refl))

#print axioms BYzSqDiag
#print axioms byz_sq_diag_iff
#print axioms byz_sq_diagonal

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
