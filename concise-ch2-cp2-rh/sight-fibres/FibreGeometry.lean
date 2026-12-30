import SightReturn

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

variable {h : X}

/-- The affine equation x³ + b = y² in the recovered arithmetic. -/
def FibrePoint (Q : X → X → Prop) (e o b x y : X) : Prop :=
  ∃ c j, hs_cube Q e o x c ∧ am_mul Q e o y y j ∧ IntrinsicSum Q c b j

/-- Both linear coefficients 3x² and 2y vanish. The curve equation is separate. -/
def FibreCritical (Q : X → X → Prop) (e o x y : X) : Prop :=
  (∃ r t, am_mul Q e o x x r ∧ IntrinsicSum Q r r t ∧ IntrinsicSum Q t r o) ∧
  IntrinsicSum Q y y o

def FibreSingular (Q : X → X → Prop) (e o b : X) : Prop :=
  ∃ x y, FibrePoint Q e o b x y ∧ FibreCritical Q e o x y

/-- Keeping both coordinate rows fixes the constant term. -/
theorem fibre_unique (w : rw_marked Q e o f M D P)
    (left : FibrePoint Q e o b x y) (right : FibrePoint Q e o c u v)
    (xu : SameRow Q x u) (yv : SameRow Q y v) : SameRow Q b c := by
  obtain ⟨_,_,⟨_,xx,xc⟩,yy,add⟩ := left
  obtain ⟨_,_,⟨_,uu,uc⟩,vv,add'⟩ := right
  have cubes := am_congr w xc uc xu (am_congr w xx uu xu xu)
  exact (an_group w).cancel ((ag_rows w cubes am_refl am_refl).mp add) add'
    (am_congr w yy vv yv yv)

theorem fibre_critical (w : rw_marked Q e o f M D P)
    (crit : FibreCritical Q e o x y) : SameRow Q x o ∧ SameRow Q y o := by
  obtain ⟨⟨r,t,xx,rr,tr⟩,yy⟩ := crit
  have g := an_group w
  obtain ⟨i,ri,two,_⟩ := ah_sum w am_unit am_unit
  obtain ⟨j,rj,three,_⟩ := ah_sum w ri am_unit
  have live := (ro_rise w (ro_add w (ro_unit w).1 (ro_unit w).1 two) (ro_unit w) three).2
  obtain ⟨s,jr,_⟩ := am_total w rj r
  have so := g.single (ad_right w g three ((ri_double w two).mpr rr) am_one_left jr) tr
  have ro := ((am_zero w jr).mp so).resolve_left live
  have xo := ((am_zero w xx).mp ro).elim (fun u => u) (fun u => u)
  exact ⟨xo,ri_half_unique w yy (g.reversible.toProbeSum.zero (ra_origin w) o).1 am_refl⟩

theorem fibre_point_zero (w : rw_marked Q e o f M D P)
    (point : FibrePoint Q e o b x y) (crit : FibreCritical Q e o x y) :
    SameRow Q b o ∧ SameRow Q x o ∧ SameRow Q y o := by
  obtain ⟨c,j,xc,yy,cb⟩ := point
  obtain ⟨xo,yo⟩ := fibre_critical w crit
  have co := (hs_cube_zero w xc).mpr xo
  have jo := (am_zero w yy).mpr (.inl yo)
  exact ⟨am_trans ((rc_add_zero w co).mp (an_swap w cb)) jo,xo,yo⟩

theorem fibre_singular (w : rw_marked Q e o f M D P) :
    FibreSingular Q e o b ↔ SameRow Q b o := by
  constructor
  · rintro ⟨x,y,point,crit⟩
    exact (fibre_point_zero w point crit).1
  intro bo
  have oo := ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1
  exact ⟨o,o,⟨o,o,⟨o,am_zero_left,am_zero_left⟩,am_zero_left,(rc_add_zero w bo).mpr am_refl⟩,
    ⟨o,o,am_zero_left,oo,oo⟩,oo⟩

/-- At t = 0, y²t = x³ + bt³ reduces to x³ = 0. The t coefficient is y². -/
theorem fibre_infinity (w : rw_marked Q e o f M D P)
    (xc : hs_cube Q e o x o) (live : ¬ (SameRow Q x o ∧ SameRow Q y o))
    (yy : am_mul Q e o y y j) : ¬ SameRow Q j o := by
  intro jo
  have yo := ((am_zero w yy).mp jo).elim (fun u => u) (fun u => u)
  exact live ⟨(hs_cube_zero w xc).mp am_refl,yo⟩


/-- The observation map alone. It assumes neither an equation for the
    output point nor a condition on singularities. -/
def FibreCoordinates (Q : X → X → Prop) (e o a n k h x y b : X) : Prop :=
  ∃ u v d, IntrinsicSum Q e a u ∧ IntrinsicSum Q e n v ∧
    hs_cube Q e o u k ∧ hs_cube Q e o v h ∧ am_mul Q e o u v x ∧
    IntrinsicSum Q h d y ∧ IntrinsicSum Q y d k ∧ am_mul Q e o d d b

theorem fibre_extract (bal : SightBalance Q e o a n k h) :
    ∃ x y b, FibreCoordinates Q e o a n k h x y b := by
  obtain ⟨u,v,x,y,d,_,b,_,eu,ev,uk,vh,uv,_,hd,yd,_,_,dd,_⟩ := bal
  exact ⟨x,y,b,u,v,d,eu,ev,uk,vh,uv,hd,yd,dd⟩

theorem fibre_nonblank (w : rw_marked Q e o f M D P) (neg : IntrinsicSum Q a n o)
    (coords : FibreCoordinates Q e o a n k h x y b)
    (ko : SameRow Q k o) (ho : SameRow Q h o) : False := by
  obtain ⟨u,v,_,eu,ev,uk,vh,_⟩ := coords
  have uo := (hs_cube_zero w uk).mp ko
  have vo := (hs_cube_zero w vh).mp ho
  have eq := (an_group w).cancel eu ev (am_trans uo (am_rev vo))
  have aa := (ag_rows w am_refl (am_rev eq) am_refl).mp neg
  have ao := ri_half_unique w aa ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1 am_refl
  exact am_one_live w (am_trans ((rc_add_zero w ao).mp eu) uo)

/-- For every admissible measurement the point is regular. The fibre
    containing that point is singular precisely on equality of the cubes. -/
theorem fibre_measured (w : rw_marked Q e o f M D P) (neg : IntrinsicSum Q a n o)
    (coords : FibreCoordinates Q e o a n k h x y b) :
    FibrePoint Q e o b x y ∧ ¬ FibreCritical Q e o x y ∧
    (FibreSingular Q e o b ↔ SameRow Q k h) := by
  have live := fibre_nonblank w neg coords
  obtain ⟨u,v,d,eu,ev,uk,vh,uv,hd,yd,dd⟩ := coords
  obtain ⟨i,uu,ui⟩ := uk
  obtain ⟨j,vv,vj⟩ := vh
  have rk := am_closed w ui (am_closed w uu (ad_axis w uu))
  have rh := am_closed w vj (am_closed w vv (ad_axis w vv))
  have ry := an_sum_axis w rh (ad_axis w dd) hd
  obtain ⟨c,kh,_⟩ := am_total w rk h
  obtain ⟨t,yy,_⟩ := am_total w ry y
  have point : FibrePoint Q e o b x y :=
    ⟨c,t,hs_cube_product w ⟨i,uu,ui⟩ ⟨j,vv,vj⟩ uv kh,yy,sight_square w rk ry hd yd kh dd yy⟩
  have dz : SameRow Q b o → SameRow Q d o := fun bo =>
    ((am_zero w dd).mp bo).elim (fun z => z) (fun z => z)
  refine ⟨point,?_,(fibre_singular w).trans ⟨?_,?_⟩⟩
  · intro crit
    obtain ⟨bo,_,yo⟩ := fibre_point_zero w point crit
    exact live (am_trans (am_rev ((rc_add_zero w (dz bo)).mp yd)) yo)
      (am_trans ((rc_add_zero w (dz bo)).mp hd) yo)
  · intro bo
    exact am_rev (am_trans ((rc_add_zero w (dz bo)).mp hd) ((rc_add_zero w (dz bo)).mp yd))
  intro eq
  have g := an_group w
  have zero := g.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨s,sum⟩ := g.reversible.toProbeSum.total d d
  have yh := (ag_rows w am_refl am_refl eq).mp yd
  have ddh := defect_assoc w sum (an_swap w hd) (an_swap w yh)
  have so := g.cancel (an_swap w ddh) (zero h).2 am_refl
  exact (am_zero w dd).mpr (.inl (ri_half_unique w sum (zero o).1 so))

#print axioms FibrePoint
#print axioms FibreCritical
#print axioms FibreSingular
#print axioms fibre_unique
#print axioms fibre_critical
#print axioms fibre_point_zero
#print axioms fibre_singular
#print axioms fibre_infinity
#print axioms FibreCoordinates
#print axioms fibre_extract
#print axioms fibre_nonblank
#print axioms fibre_measured
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
