import BCvCircleSingle
import BCvCircleTwo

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


/-- Assign each hit away from the reference column its slope through
    the chosen hit. Each of the p labels belongs to at most one hit. -/
theorem bcv_circle_other (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (ne : ¬ BVNull Q e o p E)
    (two : IntrinsicSum Q e e a) (odd : ¬ CountDvd Q e o p a)
    (sq : am_mul Q e o p p m)
    (hc : rc_count Q e o c) (hd : rc_count Q e o d) (cp : Smaller Q e o c p)
    (origin : BCvCircle Q e o E p c d) (read : CountRead Q e o C m j l)
    (sub : ∀ i, BQSeen Q e o C m i → BQSeen Q e o (BCvRing Q e o E p) m i ∧
      ¬ ∃ u, BQCell Q e o p i c u) : Within Q e o j p := by
  have grid := bq_grid w hp.1 hp.2.1 sq
  let label := fun i s => ∃ x y, rc_count Q e o x ∧ rc_count Q e o y ∧
    Smaller Q e o x p ∧ Smaller Q e o y p ∧ BQCell Q e o p i x y ∧
    BCvCircle Q e o E p x y ∧ BCvSlope Q e o p c d x y s
  have off (i x y : X) (seen : BQSeen Q e o C m i) (cell : BQCell Q e o p i x y) :
      ¬ SameRow Q c x := by
    obtain ⟨t,ti,div⟩ := cell
    exact fun eq => (sub i seen).2 ⟨y,t,ti,residue_move w div (am_rev eq)⟩
  refine bcv_conic_pack (R:=label) w hp.1 read ?_ ?_
  · intro i seen
    refine ⟨?_,?_,?_⟩
    · obtain ⟨hi,ni,im,x,y,cell,pair⟩ := (sub i seen).1
      obtain ⟨hx,hy,xp,yp⟩ := bcv_limits w hp sq hi ni im cell
      obtain ⟨s,slope⟩ := bcv_slope w hp hc hd hx hy cp xp (off i x y seen cell)
      exact ⟨s,slope.1,slope.2.1,x,y,hx,hy,xp,yp,cell,pair,slope⟩
    · rintro s t ⟨x,y,_,_,_,_,xy,_,sx⟩ ⟨u,v,_,_,_,_,uv,_,tu⟩
      obtain ⟨xu,yv⟩ := bq_cell_unique w hp.1 xy uv am_refl
      exact bcv_slope_unique w hp (off i x y seen xy) sx tu xu yv
    rintro s t ⟨x,y,hx,hy,xp,yp,cell,pair,slope⟩ st
    exact ⟨x,y,hx,hy,xp,yp,cell,pair,bcv_slope_move w slope st⟩
  rintro i j s hi hj ⟨x,y,hx,hy,xp,yp,xy,left,first⟩ ⟨u,v,hu,hv,up,vp,uv,right,second⟩
  obtain ⟨xu,yv⟩ := bcv_circle_single w hp ne two odd hc hd cp origin hx hy xp yp
    hu hv up vp left right (off i x y hi xy) (off j u v hj uv) first second
  obtain ⟨_,_,_,_,_,index⟩ := grid.2 x y hx hy xp yp
  exact am_trans (am_rev (index i x y am_refl am_refl xy)) (index j u v xu yv uv)

/-- Count pairs of squares summing to the same nonzero residue.
    The reference column contains at most two hits. Every remaining
    hit occupies a different slope through the reference hit. -/
theorem bcv_circle (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hE : Whole Q e o E) (ne : ¬ BVNull Q e o p E)
    (two : IntrinsicSum Q e e a) (odd : ¬ CountDvd Q e o p a)
    (sq : am_mul Q e o p p m) (bound : IntrinsicSum Q p a r) :
    ∃ c s, CountRead Q e o (BCvRing Q e o E p) m c s ∧ Within Q e o c r := by
  obtain ⟨c,s,read⟩ := bcv_circle_read w hp hE (count_mul w hp.1 hp.1 sq)
  refine ⟨c,s,read,?_⟩
  rcases bt_pick w read with co|⟨i,hi,ni,im,x,y,cell,hit⟩
  · have hr := count_add w hp.1 (rc_succ (count_one w) two) bound
    exact ⟨r,hr,an_swap w ((rc_add_zero w co).mpr am_refl)⟩
  obtain ⟨hx,hy,xp,_⟩ := bcv_limits w hp sq hi ni im cell
  let vert := fun j => ∃ u, BQCell Q e o p j x u
  have test : ∀ j, BQSeen Q e o (BCvRing Q e o E p) m j → vert j ∨ ¬ vert j := by
    rintro j ⟨_,_,_,u,v,uv,_⟩
    rcases hs_row_cases w u x with ux|miss
    · obtain ⟨l,lj,div⟩ := uv
      exact .inl ⟨v,l,lj,residue_move w div ux⟩
    refine .inr ?_
    rintro ⟨z,xz⟩
    exact miss (bq_cell_unique w hp.1 uv xz am_refl).1
  obtain ⟨j,l,k,t,col,other,jk⟩ := bqp_partition w test read
  have first := bcv_circle_two (E:=E) w hp sq two hx xp col (fun _ h =>
    ⟨⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩,h.2.2.2.2⟩)
  have rest := bcv_circle_other w hp ne two odd sq hx hy xp hit other (fun _ h =>
    ⟨⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩,h.2.2.2.2⟩)
  exact (bqp_join w (an_swap w jk) bound rest first).1

#print axioms bcv_circle_other
#print axioms bcv_circle
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
