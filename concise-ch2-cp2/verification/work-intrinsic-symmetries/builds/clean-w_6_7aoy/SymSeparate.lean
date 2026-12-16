import SymRows

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l j' q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace SymmetryTest
open RankTest
open MotionTest
open ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)


/- For incident axial points x and y, the squared norm of y − x
   decomposes as (1 + N(x)) + (1 + N(y)). Even the first unit
   summand rules out a displacement in all positive balls. -/
theorem incident_distance (p : Spine Q e f o) (anc : Anchor Q e)
    (m : Mobile Q e f i) (rx : Radial Q e x) (ry : Radial Q e y)
    (edge : Q x y) (step : Plus Q e f x z y) :
    ∃ w, NormGraph Q e f z w ∧ NormBelow Q e f e w := by
  have g := m.panel.moves
  have rz := ((m.panel.plus_iff _ _ _).mpr step).2.1
  obtain ⟨_,hx⟩ := adjoint_exists p rx
  obtain ⟨_,hz⟩ := adjoint_exists p rz
  obtain ⟨_,dual⟩ := g.sum_exists p.origin hx.1 hz.1
  have hy := hx.add p hz step dual
  obtain ⟨_,xx⟩ := p.product rx hx.1
  obtain ⟨_,yy⟩ := p.product ry hy.1
  obtain ⟨_,zz⟩ := p.product rz hz.1
  obtain ⟨_,xy⟩ := p.product rx hy.1
  obtain ⟨_,yx⟩ := p.product ry hx.1
  obtain ⟨_,zx⟩ := p.product rz hx.1
  obtain ⟨_,zy⟩ := p.product rz hy.1
  obtain ⟨_,zo,ex⟩ := (anchor_edge p.incidence p.moves anc (product_axis xy)).mp
    (((hy.reverse p).at_unit p xy).mp (p.symmetric edge))
  obtain ⟨_,zo',ey⟩ := (anchor_edge p.incidence p.moves anc (product_axis yx)).mp
    (((hx.reverse p).at_unit p yx).mp edge)
  obtain rfl := p.pin zo
  obtain rfl := p.pin zo'
  have sx := p.right_dist step xx zx yx
  have sy := p.right_dist step xy zy yy
  have sz := p.left_dist dual zx zz zy
  have yplus := add_chain p ex sy (g.commute p.origin (g.plus_zero (product_axis zy) p.origin))
  obtain ⟨_,xplus⟩ := g.sum_exists p.origin (.inl rfl) (product_axis xx)
  have neg := Direction.Gap.ungroup m.panel xplus sx ey
  have add := add_chain p neg sz (g.commute p.origin (g.plus_zero (product_axis zz) p.origin))
  have unit : SquareValue Q e f e := ⟨_,_,adjoint_unit p,p.unit_left (.inl rfl)⟩
  have right := square_sum p anc unit ⟨_,_,hy,yy⟩ yplus
  exact ⟨_,⟨_,adjoint_conjugate p anc hz,m.panel.drawing_comm zz⟩,
    norm_trans p anc ⟨_,⟨_,_,hx,xx⟩,xplus⟩ ⟨_,right,add⟩⟩

theorem disjoint_meetings (p : Spine Q e f o) (anc : Anchor Q e)
    (m : Mobile Q e f i) (src : Source Q e U)
    (a : Intersects Q e U x) (b : Intersects Q e U y) : ¬ Q x y := by
  intro edge
  have endpt {u : X} (hit : Intersects Q e U u) := (intersection_iff m src.2.1 src.2.2).mp hit
  have rx := map_end_axis m src.2.2 src.2.1 (endpt a)
  have ry := map_end_axis m src.2.2 src.2.1 (endpt b)
  obtain ⟨_,step⟩ := m.panel.moves.solve p.origin rx ry
  obtain ⟨_,norm,le⟩ := incident_distance p anc m rx ry edge step
  obtain ⟨_,ph,half⟩ := pos_half m (pos_unit m)
  have he := norm_pos_step p anc m ph half
  obtain ⟨_,pr,k⟩ := close_chain m rx ph
  obtain ⟨_,mj,u,v⟩ := take_sample m (both_tails m
    (at_end (endpt a) pr) (at_end (endpt b) pr))
  obtain ⟨_,val⟩ := map_live_term src.2.2 mj
  have bound := ball_to m ph step (k (u _ val) (v _ val))
  exact he.2 (norm_antisymm p ((norm_test p anc _ _).mp he.1)
    (norm_trans p anc le (norm_bound_le p anc norm bound)))

theorem no_incident_images (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (h : RankTest.Readout F e o U)
    (a : Left (Entries F) e U o e x) (b : Left (Entries F) e U o e y) :
    ¬ Links (Entries F) x y := by
  have d := r.source.diagonal.tests
  have p := r.spine
  have run := (axis_run d).mp ((trace_iff d).mp ((readout_iff F r).mp h))
  have meet {z} (l : Left (Entries F) e U o e z) : Intersects (Links (Entries F)) e U z := by
    obtain ⟨_,_,pass,me⟩ := l o (.zero p.origin)
    exact (unit_at r (pin_image p pass.1 me me).1 (survives_unit r l).1).mp l
  obtain ⟨src,get⟩ := run_lift d run
  obtain ⟨u,rfl⟩ := (flag_lift p).onto x
  obtain ⟨v,rfl⟩ := (flag_lift p).onto y
  have miss := disjoint_meetings (flag_spine p) (flag_tests d).1.geometry.anchor
    (twin_mobile (flag_tests d) (flag_twin d)) src ((get u).mpr (meet a)) ((get v).mpr (meet b))
  exact miss

theorem edge_unique_at (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (h : RankTest.Readout F e o U) (a : X) (l : Left (Entries F) e U o e a)
    (rx : Radial (Links (Entries F)) e x)
    (bound : ∀ b, Left (Entries F) e U o e b → b=x ∨ Links (Entries F) x b) :
    ∀ b, Left (Entries F) e U o e b ↔ b=a := by
  have radial {z} (t : Left (Entries F) e U o e z) : Radial (Links (Entries F)) e z := by
    obtain ⟨_,_,pass,me⟩ := t o (.zero r.spine.origin)
    exact (pin_image r.spine pass.1 me me).1
  intro b
  constructor
  · intro t
    rcases bound b t with bx|xb
    · rcases bound a l with ax|xa
      · exact bx.trans ax.symm
      exact (no_incident_images F r h t l (bx.symm ▸ xa)).elim
    rcases bound a l with ax|xa
    · exact (no_incident_images F r h l t (ax.symm ▸ xb)).elim
    exact Marks.unique r.source.diagonal.tests rx (radial t) (radial l) (.inl xb) (.inl xa)
  rintro rfl
  exact l

theorem edge_unique (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (h : RankTest.Readout F e o U) (a : X) (l : Left (Entries F) e U o e a)
    (bound : ∀ b, Left (Entries F) e U o e b → b=e ∨ Links (Entries F) e b) :
    ∀ b, Left (Entries F) e U o e b ↔ b=a :=
  edge_unique_at F r h a l (.inl rfl) bound

#print axioms incident_distance
#print axioms disjoint_meetings
#print axioms no_incident_images
#print axioms edge_unique_at
#print axioms edge_unique
end SymmetryTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
