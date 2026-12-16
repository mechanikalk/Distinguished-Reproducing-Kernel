import ContactCentre
import FibreRadius
import PositiveCoverage

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power)

open Positive ScriptSign
open ReturnFibre

/-- A diagonal label can be read at a point on which all reversals
    have the same image, namely the opposite point. No axis is named. -/
def sd_skew_cover (K : X → X → X → Prop) :=
  ∀ x d, K x x d → ∃ i j, K i i d ∧ HalfTurn (Links K) i j ∧
    ∀ D, Corresponds D K K → Crosses K D → ∀ z, D i z → j=z

theorem sd_skew_outputs (r : ReturnsAt K e f o) (cov : sd_skew_cover K) :
    ∃ i j, Cycle.OrthogonalOutputs K i j := by
  have p := r.spine
  obtain ⟨d,_,ke,_⟩ := Release.rises r e
  obtain ⟨i,j,ki,opp,rev⟩ := cov e d ke
  have ij := (ReturnFibre.reversal_iff r).mp rev
  obtain ⟨u,prod⟩ := p.product ij.radial ij.1
  have ee := line_pair p (.inl rfl) (adjoint_unit p) (p.unit_left (.inl rfl))
  obtain rfl := ReturnFibre.radius_eq r ki ke (line_pair p ij.radial ij prod) ee
  exact ⟨i,j,(Cycle.output_iff r).mpr ⟨ij,prod,half_plus p ij.radial opp⟩⟩

/-- Every skew reading admits a fixed representative of the same
    diagonal, since the coverage condition supplies a unit skew reading. -/
theorem sd_skew_fixed (r : ReturnsAt K e f o) (cov : sd_skew_cover K) :
    FixedRoots (Links K) e f := by
  apply (ReturnFibre.all_iff r).mp
  intro x d kd
  obtain ⟨i,j,ki,opp,rev⟩ := cov x d kd
  have p := r.spine
  have ad := (ReturnFibre.reversal_iff r).mp rev
  rcases p.split ad.radial with zero|live
  · obtain rfl := p.pin zero
    exact ⟨_,ki,(ReturnFibre.reversal_iff r).mpr (adjoint_zero p)⟩
  obtain ⟨anti,ne,h⟩ := (ReturnFibre.sign_iff r).mpr ⟨ad,half_plus p ad.radial opp,live⟩
  exact (ReturnFibre.single_iff r ki anti ne h).mpr (sd_skew_outputs r cov)

/-- Multiply fixed representatives by the same unit direction across
    all diagonal labels. The zero fibre is included. -/
theorem sd_skew_synthesis (r : ReturnsAt K e f o) (roots : FixedRoots (Links K) e f)
    (phase : ∃ i j, Cycle.OrthogonalOutputs K i j) : sd_skew_cover K := by
  obtain ⟨p,anc,ab,_⟩ := Release.geometry r
  obtain ⟨u,v,out⟩ := phase
  obtain ⟨uv,unit,sign⟩ := (Cycle.output_iff r).mp out
  intro x d kd
  obtain ⟨a,_,xx,_⟩ := pair_value p x x
  obtain ⟨b,fb,bb⟩ := roots a (diagonal_square p anc xx)
  obtain ⟨i,ub⟩ := p.product uv.radial fb.1
  obtain ⟨j,vb⟩ := p.product uv.1 fb.1
  have ij := product_rectangle p ab ub vb unit bb (p.unit_left xx.1)
  have ad := uv.product p fb ub (ab vb)
  have opp := p.right_dist sign ub vb (p.times_zero_left fb.1)
  exact ⟨i,j,Range.copy_entry r kd xx (line_pair p ad.radial ad ij),
    half_of_sum p opp,(ReturnFibre.reversal_iff r).mpr ad⟩

theorem sd_skew_growth (r : ReturnsAt K e f o) :
    sd_skew_cover K ↔ ∃ x, ordered_grows K x := by
  apply Iff.trans _ (ordered_expansion r).symm
  exact ⟨fun cov => ⟨sd_skew_fixed r cov,(Cycle.roots r).mp (sd_skew_outputs r cov)⟩,
    fun h => sd_skew_synthesis r h.1 ((Cycle.roots r).mpr h.2)⟩

theorem sd_skew_history (r : ReturnsAt K e f o) :
    script_sign_history K ↔ sd_skew_cover K ∧ UnitCoverage (Links K) :=
  (script_sign_history_iff r).trans ((positive_coverage_iff r).trans
    (and_congr (sd_skew_growth r).symm Iff.rfl))

/-- A single geometric comparison. Each pair of diagonal radii
    admits a perpendicular completion in one order or the other.
    Its added squared length is represented by a point whose
    common reversal is its opposite. The scale is read from K. -/
theorem sd_skew_perpendicular (r : ReturnsAt K e f o) :
    let Q := Links K
    script_sign_history K ↔
      ∃ l h, ConstantRow K l h ∧ ∀ x y, ∃ a b i j c,
        Projective.pairing Q h x x a ∧ Projective.pairing Q h y y b ∧
        Projective.pairing Q h i i c ∧ HalfTurn Q i j ∧
        (∀ D, Corresponds D K K → Crosses K D → ∀ z, D i z → j=z) ∧
        (PerpendicularSum Q h a c b ∨ PerpendicularSum Q h b c a) := by
  intro Q
  obtain ⟨p,anc,ab,_⟩ := Release.geometry r
  have op := Seed.moves p.incidence p.moves
  apply (sd_skew_history r).trans
  constructor
  · rintro ⟨cov,all⟩
    have lift (c : X) (sc : SquareValue Q e f c) :
        ∃ i j, Projective.pairing Q e i i c ∧ HalfTurn Q i j ∧
          ∀ D, Corresponds D K K → Crosses K D → ∀ z, D i z → j=z := by
      obtain ⟨x,xx,_⟩ := perpendicular_square p anc e sc
      obtain ⟨d,_,kx,_⟩ := Release.rises r x
      obtain ⟨i,j,ki,opp,rev⟩ := cov x d kx
      obtain ⟨a,_,ii,_⟩ := pair_value p i i
      have eq := ReturnFibre.radius_eq r ki kx ii xx
      exact ⟨i,j,eq ▸ ii,opp,rev⟩
    refine ⟨o,e,r.1.1,?_⟩
    intro x y
    obtain ⟨a,_,xx,_⟩ := pair_value p x x
    obtain ⟨b,_,yy,_⟩ := pair_value p y y
    have sa := diagonal_square p anc xx
    have sb := diagonal_square p anc yy
    rcases (unit_coverage_iff p anc ab).mp all a b sa sb with ⟨c,sc,ac⟩|⟨c,sc,bc⟩
    · obtain ⟨i,j,ii,opp,rev⟩ := lift c sc
      exact ⟨a,b,i,j,c,xx,yy,ii,opp,rev,.inl ((perpendicular_sum p anc a c b).mpr ⟨sa,sc,ac⟩)⟩
    obtain ⟨i,j,ii,opp,rev⟩ := lift c sc
    exact ⟨a,b,i,j,c,xx,yy,ii,opp,rev,.inr ((perpendicular_sum p anc b c a).mpr ⟨sb,sc,bc⟩)⟩
  rintro ⟨l,h,row,complete⟩
  have scale : h=e := datum_functional r.datum _ _ _ _ (row o) (positive_column r l)
  subst h
  constructor
  · intro x d kx
    obtain ⟨a,b,i,j,c,oo,xx,ii,opp,rev,order⟩ := complete o x
    have zero := pair_unique p oo (origin_pair p o)
    subst a
    have cb : c=b := by
      rcases order with oc|bc
      · have s := ((perpendicular_sum p anc _ _ _).mp oc).2.2
        exact op.single p.origin (op.commute p.origin (op.plus_zero ii.1 p.origin)) s
      obtain ⟨sb,sc,s⟩ := (perpendicular_sum p anc _ _ _).mp bc
      have bo : b=o := norm_antisymm p ⟨c,sc,s⟩
        ⟨b,sb,op.commute p.origin (op.plus_zero xx.1 p.origin)⟩
      exact (p.pin ((norm_equal p s).mp bo)).trans bo.symm
    exact ⟨i,j,Range.copy_entry r kx xx (cb ▸ ii),opp,rev⟩
  apply (unit_coverage_iff p anc ab).mpr
  intro a b sa sb
  obtain ⟨x,xx,_⟩ := perpendicular_square p anc e sa
  obtain ⟨y,yy,_⟩ := perpendicular_square p anc e sb
  obtain ⟨u,v,i,j,c,xu,yv,_,_,_,order⟩ := complete x y
  obtain rfl := pair_unique p xu xx
  obtain rfl := pair_unique p yv yy
  rcases order with ac|bc
  · exact .inl ⟨c,((perpendicular_sum p anc _ _ _).mp ac).2⟩
  exact .inr ⟨c,((perpendicular_sum p anc _ _ _).mp bc).2⟩

#print axioms sd_skew_perpendicular
#print axioms sd_skew_cover
#print axioms sd_skew_outputs
#print axioms sd_skew_fixed
#print axioms sd_skew_synthesis
#print axioms sd_skew_growth
#print axioms sd_skew_history
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
