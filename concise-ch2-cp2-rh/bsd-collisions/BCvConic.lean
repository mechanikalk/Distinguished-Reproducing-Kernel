import BCvSlopeSingle
import BCvConicCell
import BCvInject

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
theorem bcv_conic_other (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (na : ¬ BVNull Q e o p A)
    (two : IntrinsicSum Q e e a) (three : IntrinsicSum Q a e b)
    (good : ¬ CountDvd Q e o p b) (grid : BQGrid Q e o p m)
    (hc : rc_count Q e o c) (hd : rc_count Q e o d) (cp : Smaller Q e o c p)
    (origin : BCvPair Q e o A p c d) (read : CountRead Q e o C m j l)
    (sub : ∀ i, BQSeen Q e o C m i → BQSeen Q e o (BCvHit Q e o A p) m i ∧
      ¬ ∃ u, BQCell Q e o p i c u) : Within Q e o j p := by
  let label := fun i s => ∃ x y, rc_count Q e o x ∧ rc_count Q e o y ∧
    Smaller Q e o x p ∧ Smaller Q e o y p ∧ BQCell Q e o p i x y ∧
    BCvPair Q e o A p x y ∧ BCvSlope Q e o p c d x y s
  have off (i x y : X) (seen : BQSeen Q e o C m i) (cell : BQCell Q e o p i x y) :
      ¬ SameRow Q c x := by
    obtain ⟨t,ti,div⟩ := cell
    exact fun eq => (sub i seen).2 ⟨y,t,ti,residue_move w div (am_rev eq)⟩
  refine bcv_conic_pack (R:=label) w hp.1 read ?_ ?_
  · intro i seen
    refine ⟨?_,?_,?_⟩
    · obtain ⟨x,y,hx,hy,xp,yp,cell,pair⟩ := bcv_conic_cell w grid (sub i seen).1
      obtain ⟨s,slope⟩ := bcv_slope w hp hc hd hx hy cp xp (off i x y seen cell)
      exact ⟨s,slope.1,slope.2.1,x,y,hx,hy,xp,yp,cell,pair,slope⟩
    · rintro s t ⟨x,y,_,_,_,_,xy,_,sx⟩ ⟨u,v,_,_,_,_,uv,_,tu⟩
      obtain ⟨xu,yv⟩ := bq_cell_unique w hp.1 xy uv am_refl
      exact bcv_slope_unique w hp (off i x y seen xy) sx tu xu yv
    rintro s t ⟨x,y,hx,hy,xp,yp,cell,pair,slope⟩ st
    exact ⟨x,y,hx,hy,xp,yp,cell,pair,bcv_slope_move w slope st⟩
  rintro i j s hi hj ⟨x,y,hx,hy,xp,yp,xy,left,first⟩ ⟨u,v,hu,hv,up,vp,uv,right,second⟩
  obtain ⟨xu,yv⟩ := bcv_slope_single w hp na two three good hc hd cp origin hx hy xp yp
    hu hv up vp left right (off i x y hi xy) (off j u v hj uv) first second
  obtain ⟨_,_,_,_,_,index⟩ := grid.2 x y hx hy xp yp
  exact am_trans (am_rev (index i x y am_refl am_refl xy)) (index j u v xu yv uv)

/-- Count the collisions x²+xy+y²+A = 0 on the original grid.
    A hit supplies a reference column with at most two entries.
    All remaining hits have distinct slopes through that hit. -/
theorem bcv_conic (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (na : ¬ BVNull Q e o p A)
    (two : IntrinsicSum Q e e a) (three : IntrinsicSum Q a e b)
    (good : ¬ CountDvd Q e o p b) (sq : am_mul Q e o p p m)
    (read : CountRead Q e o (BCvHit Q e o A p) m c s)
    (bound : IntrinsicSum Q p a r) : Within Q e o c r := by
  have grid := bq_grid w hp.1 hp.2.1 sq
  rcases bt_pick w read with co|⟨i,seen⟩
  · have hr := count_add w hp.1 (rc_succ (count_one w) two) bound
    exact ⟨r,hr,an_swap w ((rc_add_zero w co).mpr am_refl)⟩
  obtain ⟨x,y,hx,hy,xp,_,_,pair⟩ := bcv_conic_cell w grid seen
  let vert := fun j => ∃ u, BQCell Q e o p j x u
  have test : ∀ j, BQSeen Q e o (BCvHit Q e o A p) m j → vert j ∨ ¬ vert j := by
    rintro j ⟨_,_,_,u,v,cell,_⟩
    rcases hs_row_cases w u x with ux|ne
    · obtain ⟨l,lj,div⟩ := cell
      exact .inl ⟨v,l,lj,residue_move w div ux⟩
    refine .inr ?_
    rintro ⟨z,xz⟩
    exact ne (bq_cell_unique w hp.1 cell xz am_refl).1
  obtain ⟨j,l,k,t,col,other,jk⟩ := bqp_partition w test read
  have first := bcv_conic_two (A:=A) w hp grid two hx xp col (fun _ h =>
    ⟨⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩,h.2.2.2.2⟩)
  have rest := bcv_conic_other w hp na two three good grid hx hy xp pair other (fun _ h =>
    ⟨⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩,h.2.2.2.2⟩)
  exact (bqp_join w (an_swap w jk) bound rest first).1

#print axioms bcv_conic_other
#print axioms bcv_conic
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
