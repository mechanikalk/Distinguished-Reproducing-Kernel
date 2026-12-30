import BCvRows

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

/-- A selected column has exactly the hits of the second coordinate.
    In one direction forget the fixed coordinate, in the other restore it. -/
theorem bcv_rect_column (w : rw_marked Q e o f M D P) {W Y : X → Prop}
    (hp : CountPrime Q e o p) (sq : am_mul Q e o p p m)
    (hd : rc_count Q e o d) (dp : Smaller Q e o d p) (hit : C d)
    (ys : BCvRow Q e o p W H')
    (col : BCvTable Q e o p m Y (fun x y => SameRow Q x d ∧ C x ∧ H' y))
    (right : CountRead Q e o W p b j) (read : CountRead Q e o Y m a i) :
    SameRow Q a b := by
  have cells := bq_grid w hp.1 hp.2.1 sq
  have grp := an_group w
  let pair := fun i j => ∃ y, BQCell Q e o p i d y ∧ IntrinsicSum Q y e j
  refine count_bound_antisymm w (bcv_inject (R:=pair) w read right ?_ ?_)
    (bcv_inject (R:=fun j i => pair i j) w right read ?_ ?_)
  · rintro i ⟨hi,ni,im,seen⟩
    obtain ⟨x,y,_,hy,_,yp,cell,_⟩ := cells.1 i hi ni im
    obtain ⟨xd,_,good⟩ := (col i x y hi ni im cell).mp seen
    obtain ⟨j,yj⟩ := grp.reversible.toProbeSum.total y e
    obtain ⟨v,hv,nv,yv⟩ := yp
    obtain ⟨r,hr,rv⟩ := (rc_cases hv).resolve_left nv
    have jp : Within Q e o j p := ⟨r,hr,defect_assoc w yj (an_swap w rv) yv⟩
    obtain ⟨l,li,div⟩ := cell
    exact ⟨j,rc_succ hy yj,roc_live w hy yj,jp,
      fun z jz => (ys z y hy ⟨v,hv,nv,yv⟩ ((ag_rows w am_refl am_refl jz).mp yj)).mpr good,
      y,⟨l,li,residue_move w div xd⟩,yj⟩
  · rintro i j x y _ _ ⟨r,⟨l,li,_,_,_,a,pr,ad⟩,rx⟩ ⟨s,⟨n,nj,_,_,_,b,ps,bd⟩,sy⟩ xy
    have ab := am_congr w pr ps am_refl (rc_injective w rx sy xy)
    have ln := grp.single ((ag_rows w ab am_refl am_refl).mp ad) bd
    exact grp.single ((ag_rows w ln am_refl am_refl).mp li) nj
  · rintro j ⟨hj,nj,jp,good⟩
    obtain ⟨y,hy,yj⟩ := (rc_cases hj).resolve_left nj
    have yp := bh_up w ⟨e,count_one w,am_one_live w,yj⟩ jp
    obtain ⟨i,hi,ni,im,cell,_⟩ := cells.2 d y hd hy dp yp
    refine ⟨i,hi,ni,im,?_,y,cell,yj⟩
    intro z iz
    obtain ⟨v,hv,iv⟩ := im
    obtain ⟨l,li,div⟩ := cell
    exact (col z d y (count_move w hi iz) (fun zo => ni (am_trans iz zo))
      ⟨v,hv,(ag_rows w iz am_refl am_refl).mp iv⟩
      ⟨l,(ag_rows w am_refl am_refl iz).mp li,div⟩).mpr
      ⟨am_refl,hit,(ys j y hy yp yj).mp good⟩
  rintro i j x y _ _ ⟨r,cell,ri⟩ ⟨s,other,sj⟩ xy
  have rs := (bq_cell_unique w hp.1 cell other xy).2
  exact grp.single ((ag_rows w rs am_refl am_refl).mp ri) sj

/-- Separate the final column. Only the common first coordinate is
    tested in the split, leaving the second coordinate unrestricted. -/
theorem bcv_rect_split (w : rw_marked Q e o f M D P) {Y : X → Prop}
    (hp : CountPrime Q e o p) (sq : am_mul Q e o p p m) (uv : IntrinsicSum Q u e v)
    (table : BCvTable Q e o p m Y (fun x y => Smaller Q e o x v ∧ C x ∧ H' y))
    (grid : CountRead Q e o Y m c k) :
    ∃ A B : X → Prop, ∃ a b i j,
      BCvTable Q e o p m A (fun x y => Smaller Q e o x u ∧ C x ∧ H' y) ∧
      BCvTable Q e o p m B (fun x y => SameRow Q x u ∧ C x ∧ H' y) ∧
      CountRead Q e o A m a i ∧ CountRead Q e o B m b j ∧ IntrinsicSum Q a b c := by
  let last := fun i => ∃ y, BQCell Q e o p i u y
  have test : ∀ i, BQSeen Q e o Y m i → last i ∨ ¬ last i := by
    rintro i ⟨hi,ni,im,_⟩
    obtain ⟨x,y,_,_,_,_,cell,unique⟩ := (bq_grid w hp.1 hp.2.1 sq).1 i hi ni im
    rcases hs_row_cases w x u with xu|ne
    · obtain ⟨l,li,div⟩ := cell
      exact .inl ⟨y,l,li,residue_move w div xu⟩
    exact .inr (fun ⟨r,other⟩ => ne (unique i u r am_refl other).1)
  obtain ⟨b,j,a,i,yes,no,ba⟩ := bqp_partition (U:=last) w test grid
  refine ⟨_,_,a,b,i,j,?_,?_,no,yes,an_swap w ba⟩
  · intro z x y hz nz zm cell
    constructor
    · rintro ⟨seen,miss⟩
      obtain ⟨⟨d,hd,nd,xd⟩,cx,hy⟩ := (table z x y hz nz zm cell).mp seen
      obtain ⟨r,hr,rd⟩ := (rc_cases hd).resolve_left nd
      obtain ⟨s,xr⟩ := (an_group w).reversible.toProbeSum.total x r
      have su := rc_injective w (defect_assoc w xr rd xd) uv am_refl
      refine ⟨⟨r,hr,?_,(ag_rows w am_refl am_refl su).mp xr⟩,cx,hy⟩
      intro ro
      obtain ⟨l,lz,div⟩ := cell
      exact miss ⟨y,l,lz,residue_move w div (am_trans ((rc_add_zero w ro).mp xr) su)⟩
    rintro ⟨⟨d,hd,nd,xd⟩,cx,hy⟩
    refine ⟨(table z x y hz nz zm cell).mpr ⟨bh_up w ⟨d,hd,nd,xd⟩ ⟨e,count_one w,uv⟩,cx,hy⟩,?_⟩
    rintro ⟨r,other⟩
    have xu := (bq_cell_unique w hp.1 cell other am_refl).1
    exact nd ((an_group w).cancel xd ((an_group w).reversible.toProbeSum.zero (ra_origin w) x).2
      (am_rev xu))
  intro z x y hz nz zm cell
  constructor
  · rintro ⟨seen,r,other⟩
    exact ⟨(bq_cell_unique w hp.1 cell other am_refl).1,((table z x y hz nz zm cell).mp seen).2⟩
  rintro ⟨xu,cx,hy⟩
  have xv := (ag_rows w (am_rev xu) am_refl am_refl).mp uv
  obtain ⟨l,lz,div⟩ := cell
  exact ⟨(table z x y hz nz zm ⟨l,lz,div⟩).mpr ⟨⟨e,count_one w,am_one_live w,xv⟩,cx,hy⟩,
    y,l,lz,residue_move w div xu⟩

/-- The count for a pair of independent coordinate tests is the
    product of their counts on the two original residue scans. -/
theorem bcv_rectangle (w : rw_marked Q e o f M D P) {V W Y : X → Prop}
    (hp : CountPrime Q e o p) (sq : am_mul Q e o p p m)
    (xs : BCvRow Q e o p V C) (ys : BCvRow Q e o p W H')
    (table : BCvTable Q e o p m Y (fun x y => C x ∧ H' y))
    (left : CountRead Q e o V p a i) (right : CountRead Q e o W p b j)
    (grid : CountRead Q e o Y m c k) : am_mul Q e o a b c := by
  have cells := bq_grid w hp.1 hp.2.1 sq
  have full : BCvTable Q e o p m Y (fun x y => Smaller Q e o x p ∧ C x ∧ H' y) := by
    intro t x y ht nt tm cell
    have iff' := table t x y ht nt tm cell
    obtain ⟨_,_,_,_,xp,_⟩ := cell
    exact ⟨fun hit => ⟨xp,iff'.mp hit⟩,fun hit => iff'.mpr hit.2⟩
  refine left (fun u a _ => Within Q e o u p → ∀ (Z : X → Prop) c k,
    BCvTable Q e o p m Z (fun x y => Smaller Q e o x u ∧ C x ∧ H' y) →
    CountRead Q e o Z m c k → am_mul Q e o a b c) ?_ ?_ (bo_inside w) Y c k full grid
  · intro u a _ uo ao _ _ Z c k tbl read
    have co : SameRow Q c o := by
      refine bqp_empty w read ?_
      rintro i ⟨hi,ni,im,seen⟩
      obtain ⟨x,y,hx,_,_,_,cell,_⟩ := cells.1 i hi ni im
      obtain ⟨⟨v,hv,nv,xv⟩,_⟩ := (tbl i x y hi ni im cell).mp seen
      exact nv (ro_proper w (roc_nonnegative w hx) (roc_nonnegative w hv)
        ((ag_rows w am_refl am_refl uo).mp xv)).2
    exact am_move w am_zero_left (am_rev ao) am_refl (am_rev co)
  intro u v a _ d _ hu ih uv step vp Z c k tbl read
  obtain ⟨A,B,s,t,_,_,old,last,one,two,st⟩ := bcv_rect_split w hp sq uv tbl read
  have prod := ih (within_trans w ⟨e,count_one w,uv⟩ vp) A s _ old one
  have up := bh_up w ⟨e,count_one w,am_one_live w,uv⟩ vp
  rcases step with ⟨hit,ad,_⟩|⟨miss,ad,_⟩
  · have tb := bcv_rect_column w hp sq hu up ((xs v u hu up uv).mp hit) ys last right two
    obtain ⟨z,dz,_⟩ := am_total w (an_sum_axis w (ad_axis w prod) am_unit ad) b
    have sz := ad_right w (an_group w) ad prod am_one_left dz
    exact am_move w dz am_refl am_refl ((an_group w).single ((ag_rows w am_refl (am_rev tb) am_refl).mp sz) st)
  have to' : SameRow Q t o := by
    refine bqp_empty w two ?_
    rintro z ⟨hz,nz,zm,seen⟩
    obtain ⟨x,y,hx,_,xp,_,cell,_⟩ := cells.1 z hz nz zm
    obtain ⟨xu,cx,_⟩ := (last z x y hz nz zm cell).mp seen
    exact miss ((xs v x hx xp ((ag_rows w (am_rev xu) am_refl am_refl).mp uv)).mpr cx)
  exact am_move w prod ad am_refl ((rc_add_zero w to').mp st)

#print axioms bcv_rect_column
#print axioms bcv_rect_split
#print axioms bcv_rectangle
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
