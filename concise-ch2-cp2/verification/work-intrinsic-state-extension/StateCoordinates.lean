import StateOperators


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
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

/-- Two arbitrary pairing values can be prescribed independently.
    In an oriented frame the two equations are triangular. -/
theorem st_solve (p : Spine Q e f o) (g : Grid Q e f y b v)
    (ny : ¬ Origin Q y) (nb : ¬ Origin Q b)
    (ra : Radial Q e a) (rd : Radial Q e d) :
    ∃ x, Projective.pairing Q e x y a ∧ Projective.pairing Q e x v d := by
  obtain ⟨_,u⟩ := adjoint_exists p g.1
  obtain ⟨_,z⟩ := adjoint_exists p g.2.1
  obtain ⟨_,rl,ml,_⟩ := p.divide_right u.1 (u.live p ny) ra
  have op := Seed.moves p.incidence p.moves
  obtain ⟨_,sum⟩ := op.solve p.origin ra rd
  have rt := ((p.incidence.projective_plus p.moves _ _ _).mpr sum).2.1
  obtain ⟨_,rr,mr,_⟩ := p.divide_right z.1 (z.live p nb) rt
  obtain ⟨x,h⟩ := p.incidence.make p.moves rl rr
  exact ⟨x,pair_grid p h (p.row_zero g.1) u (adjoint_zero p) ml
    (p.times_zero_right rr) (op.plus_zero ra p.origin),pair_grid p h g u z ml mr sum⟩

theorem st_pin (p : Spine Q e f o) (g : Grid Q e f y b v)
    (ny : ¬ Origin Q y) (nb : ¬ Origin Q b)
    (sy : SameProbes Q x y z y) (sv : SameProbes Q x v z v) : SameRow Q x z := by
  obtain ⟨i,j,h⟩ := p.cover x
  obtain ⟨k,l,t⟩ := p.cover z
  obtain ⟨_,u⟩ := adjoint_exists p g.1
  obtain ⟨_,w⟩ := adjoint_exists p g.2.1
  obtain ⟨_,m⟩ := p.product h.1 u.1
  obtain ⟨_,n⟩ := p.product t.1 u.1
  have op := Seed.moves p.incidence p.moves
  have xy := pair_grid p h (p.row_zero g.1) u (adjoint_zero p) m (p.times_zero_right h.2.1)
    (op.plus_zero (product_axis m) p.origin)
  have zy := pair_grid p t (p.row_zero g.1) u (adjoint_zero p) n (p.times_zero_right t.2.1)
    (op.plus_zero (product_axis n) p.origin)
  obtain rfl := (probe_equal p xy zy).mp sy
  obtain rfl := p.cancel_right (u.live p ny) m n
  obtain ⟨_,a⟩ := p.product h.2.1 w.1
  obtain ⟨_,d⟩ := p.product t.2.1 w.1
  obtain ⟨_,ma⟩ := op.sum_exists p.origin (product_axis m) (product_axis a)
  obtain ⟨_,md⟩ := op.sum_exists p.origin (product_axis m) (product_axis d)
  obtain rfl := (probe_equal p (pair_grid p h g u w m a ma)
    (pair_grid p t g u w m d md)).mp sv
  obtain rfl := op.cancel p.origin ma md
  obtain rfl := p.cancel_right (w.live p nb) a d
  exact p.labels h t

/-- Any two prescribed comparisons have a simultaneous representative
    at the two anchors, unique up to the incidence row. -/
theorem st_coordinates (r : ReturnsAt K e f o) (ny : ¬ Origin (Links K) y)
    (sv : SameProbes (Links K) y y v y) (fresh : ¬ SameRow (Links K) v y) :
    (∀ a b c d, ∃ x, SameProbes (Links K) a b x y ∧ SameProbes (Links K) c d x v) ∧
    (∀ x z, SameProbes (Links K) x y z y → SameProbes (Links K) x v z v →
      SameRow (Links K) x z) := by
  obtain ⟨y',D,cpl,yy,al⟩ := r.rawOrient y
  obtain ⟨v',vv⟩ := cpl.1 v
  have br := cpl.bridge
  have p := r.spine
  have push {a b c d j k l m : X} (aj : D a j) (bk : D b k) (cl : D c l) (dm : D d m)
      (s : SameProbes (Links K) a b c d) : SameProbes (Links K) j k l m :=
    fun U dil => (st_transport r cpl aj bk U dil).symm.trans
      ((s U dil).trans (st_transport r cpl cl dm U dil))
  have back {a b c d : X} (ac : D a c) (bd : D b d) (h : SameRow (Links K) c d) :
      SameRow (Links K) a b := by
    intro i
    obtain ⟨j,ij⟩ := br.left i
    exact (br.edge ac ij).trans ((h j).trans (br.edge bd ij).symm)
  have ny' : ¬ Origin (Links K) y' := fun z => ny ((br.origin yy).mpr z)
  obtain ⟨b,g,nb⟩ := st_offset p ((p.aligned_axis _).mp al) ny'
    (push yy yy vv yy sv) (fun h => fresh (back vv yy h))
  constructor
  · intro a b c d
    obtain ⟨_,ra,ab,_⟩ := pair_value p a b
    obtain ⟨_,rd,cd,_⟩ := pair_value p c d
    obtain ⟨t,ty,tv⟩ := st_solve p g ny' nb ra rd
    obtain ⟨x,xt⟩ := br.right t
    exact ⟨x,fun U dil => ((probe_equal p ab ty).mpr rfl U dil).trans
      (st_transport r cpl xt yy U dil).symm,fun U dil =>
      ((probe_equal p cd tv).mpr rfl U dil).trans (st_transport r cpl xt vv U dil).symm⟩
  intro x z l h
  obtain ⟨_,xx⟩ := br.left x
  obtain ⟨_,zz⟩ := br.left z
  exact back xx zz (st_pin p g ny' nb (push xx yy zz yy l) (push xx vv zz vv h))

#print axioms st_solve
#print axioms st_pin
#print axioms st_coordinates
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
