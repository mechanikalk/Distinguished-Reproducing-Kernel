import RadialGrowthEntry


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


variable {s q n : X}

/-- Scalar interpretation of a reading at x/k. The candidate pairing
    is a, the scaled pairing is b and z is the reported label. -/
def dc_part (Q : X → X → Prop) (e k z a : X) :=
  ∃ b c d, Projective.times Q e k b a ∧ Projective.plus Q e b c e ∧
    Cube Q e c d ∧ FlipLabel Q e d z

/-- The decoder only uses the three labels, the unit and scalar operations. -/
def dc_reading (Q : X → X → Prop) (e s t w a : X) :=
  ∃ k l, Projective.plus Q e e e k ∧ Projective.plus Q e k e l ∧
    dc_part Q e e s a ∧ dc_part Q e k t a ∧ dc_part Q e l w a

theorem dc_cube (p : Spine Q e f o) (rk : Radial Q e k) :
    ∃ c, Cube Q e k c := by
  obtain ⟨u,kk⟩ := p.product rk rk
  obtain ⟨c,uk⟩ := p.product (product_axis kk) rk
  have mul := p.incidence.projective_times p.moves
  exact ⟨c,u,(mul _ _ _).mpr kk,(mul _ _ _).mpr uk⟩

theorem dc_gap (p : Spine Q e f o) (v : dc_part Q e k z a) :
    ∃ x, Plus Q e f a x k := by
  obtain ⟨_,_,_,m,_,_⟩ := v
  exact (Seed.moves p.incidence p.moves).solve p.origin
    (product_axis ((p.incidence.projective_times p.moves _ _ _).mp m)) m.1

theorem dc_factor (p : Spine Q e f o) (ab : Abelian Q e f) (v : dc_part Q e k z a)
    (sum : Plus Q e f a x k) (ku : Cube Q e k u) (xw : Cube Q e x w) :
    ∃ d, FlipLabel Q e d z ∧ Times Q e f u d w := by
  obtain ⟨b,c,d,prod,add,cube,flip⟩ := v
  have op := Seed.moves p.incidence p.moves
  have mul := p.incidence.projective_times p.moves
  obtain ⟨j,kc⟩ := p.product prod.1 add.2.1
  have step := p.left_dist ((p.incidence.projective_plus p.moves _ _ _).mp add)
    ((mul _ _ _).mp prod) kc (p.unit_right prod.1)
  obtain rfl := op.cancel p.origin step sum
  exact ⟨d,flip,cube_product p ab kc ku cube xw⟩

/-- Recover equality of (k-a)^3 and (k-b)^3 from one matching label. -/
theorem dc_match (p : Spine Q e f o) (ab : Abelian Q e f)
    (v : dc_part Q e k z a) (w : dc_part Q e k z b)
    (ax : Plus Q e f a x k) (by' : Plus Q e f b y k) : CubeMatch Q e x y := by
  have add := p.incidence.projective_plus p.moves
  obtain ⟨u,ku⟩ := dc_cube p ax.1
  obtain ⟨i,xi⟩ := dc_cube p ((add _ _ _).mpr ax).2.1
  obtain ⟨j,yj⟩ := dc_cube p ((add _ _ _).mpr by').2.1
  obtain ⟨d,l,t⟩ := dc_factor p ab v ax ku xi
  obtain ⟨g,r,s⟩ := dc_factor p ab w by' ku yj
  obtain rfl := flip_label_cancel p l r
  obtain rfl := p.incidence.rays.single t s
  exact ⟨_,xi,yj⟩
/-- Differences of the three cubes recover the scaled pairing uniquely. -/
theorem dc_decode_unique (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (l : dc_reading Q e s t w a) (r : dc_reading Q e s t w b) : a = b := by
  obtain ⟨k,n,hk,hn,as',at',aw⟩ := l
  obtain ⟨j,g,hj,hg,bs,bt,bw⟩ := r
  have add := p.incidence.projective_plus p.moves
  have op := Seed.moves p.incidence p.moves
  obtain rfl := p.incidence.single p.moves ((add _ _ _).mp hk) ((add _ _ _).mp hj)
  obtain rfl := p.incidence.single p.moves ((add _ _ _).mp hn) ((add _ _ _).mp hg)
  obtain ⟨x,gx⟩ := dc_gap p as'
  obtain ⟨y,gy⟩ := dc_gap p bs
  obtain ⟨i,xi⟩ := op.sum_exists p.origin ((add _ _ _).mpr gx).2.1 hk.1
  obtain ⟨j,yj⟩ := op.sum_exists p.origin ((add _ _ _).mpr gy).2.1 hk.1
  obtain ⟨u,iu⟩ := op.sum_exists p.origin xi.1 hk.1
  obtain ⟨v,jv⟩ := op.sum_exists p.origin yj.1 hk.1
  have gi := add_chain p gx xi ((add _ _ _).mp hk)
  have gj := add_chain p gy yj ((add _ _ _).mp hk)
  have gu := add_chain p gi iu ((add _ _ _).mp hn)
  have gv := add_chain p gj jv ((add _ _ _).mp hn)
  have eq := three_cubes p anc xi yj iu jv (dc_match p ab as' bs gx gy)
    (dc_match p ab at' bt gi gj) (dc_match p ab aw bw gu gv)
  exact op.cancel p.origin (eq ▸ op.commute p.origin gx) (op.commute p.origin gy)

#print axioms dc_part
#print axioms dc_reading
#print axioms dc_cube
#print axioms dc_gap
#print axioms dc_factor
#print axioms dc_match
#print axioms dc_decode_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
