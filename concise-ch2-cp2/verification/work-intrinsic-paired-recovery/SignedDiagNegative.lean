import SignedDiagRadius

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
open ReversalAxis
variable {D : X → X → Prop}

/-- If z² is the reciprocal of a³ then (za²)² = a.
    This direction does not extract a preassigned sign or root. -/
theorem sd_negative_cancel (p : Spine Q e f o) (ab : Abelian Q e f)
    (aa : Times Q e f a a b) (ba : Times Q e f b a c)
    (cd : Times Q e f c d e) (zz : Times Q e f z z d) :
    ∃ w, Times Q e f w w a := by
  have ra := (product_axes aa).1
  have rb := product_axis aa
  obtain ⟨t,bb⟩ := p.product rb rb
  have ca := p.associate ba aa bb
  have td := p.associate (ab ca) cd (p.unit_right ra)
  obtain ⟨w,zb⟩ := p.product (product_axes zz).1 rb
  exact ⟨w,product_rectangle p ab zb zb zz bb (ab td)⟩

/-- Realize the reciprocal cube of every nonzero hyperbolic gap
    on the diagonal of the negative companion, on just one ray. -/
theorem sd_negative_cell (p : Spine Q e f o) (sn : SquareValue Q e f h)
    (gap : Plus Q e f h a e) (na : ¬ Origin Q a) :
    ∃ x b c d, Radial Q e x ∧ Dual Q e false x x d ∧ ¬ Origin Q d ∧
      Times Q e f a a b ∧ Times Q e f b a c ∧ Times Q e f c d e := by
  obtain ⟨x,y,xy,norm⟩ := sn
  have mul := p.incidence.projective_times p.moves
  have sum := (p.incidence.projective_plus p.moves _ _ _).mpr gap
  have ra := sum.2.1
  obtain ⟨b,aa⟩ := p.product ra ra
  obtain ⟨c,ba⟩ := p.product (product_axis aa) ra
  have nc := p.product_nonzero (p.product_nonzero na na aa) na ba
  obtain ⟨d,_,nd,cd,_⟩ := p.two_sided_inverse (product_axis ba) nc
  have cell : Dual Q e false x x d :=
    ⟨a,⟨h,line_pair p xy.radial xy norm,sum⟩,c,
      ⟨b,(mul _ _ _).mpr aa,(mul _ _ _).mpr ba⟩,.inr ((mul _ _ _).mpr cd)⟩
  exact ⟨x,b,c,d,xy.radial,cell,nd,aa,ba,cd⟩

theorem sd_negative_axis (p : Spine Q e f o) (cell : Dual Q e false x y d) :
    Radial Q e d := by
  obtain ⟨_,_,_,_,alt⟩ := cell
  rcases alt with zero|inv
  · exact zero_axis zero.2
  exact (product_axes ((p.incidence.projective_times p.moves _ _ _).mp inv)).2

/-- All compact histories can be tested on the nonzero diagonal
    outputs of the negative companion along a single axis. -/
theorem sd_negative_history (r : ReturnsAt K e f o) :
    let Q := Links K
    script_sign_history K ↔ ∀ x d, Radial Q e x → Dual Q e false x x d → ¬ Origin Q d →
      ∃ D z, Dilation Q D ∧ D e z ∧ D z d := by
  intro Q
  obtain ⟨p,_,ab,_⟩ := geometry r
  constructor
  · intro hist x d _ cell _
    obtain ⟨z,zz⟩ := script_sign_all_squares r ((script_sign_history_iff r).mp hist) d
      (sd_negative_axis p cell)
    obtain ⟨D,g,ez⟩ := p.moves.dilations z (product_axes zz).1
    obtain ⟨w,zw⟩ := g.total z
    have sq := scaled_value p (g.ray ez)
      (show ProjectiveScale Q e z z w from ⟨g.ray ez,D,w,g,ez,zw,fun _ => Iff.rfl⟩)
    exact ⟨D,z,g,ez,p.incidence.rays.single sq zz ▸ zw⟩
  intro test
  apply (sd_radius_history r).mpr
  intro h a sn gap
  have ra := ((p.incidence.projective_plus p.moves _ _ _).mpr gap).2.1
  rcases p.split ra with zero|na
  · obtain rfl := p.pin zero
    exact ⟨_,p.times_zero_left ra⟩
  obtain ⟨x,b,c,d,rx,cell,nd,aa,ba,cd⟩ := sd_negative_cell p sn gap na
  obtain ⟨D,z,g,ez,zd⟩ := test x d rx cell nd
  have zz := scaled_value p (g.ray ez)
    (show ProjectiveScale Q e z z d from ⟨g.ray ez,D,d,g,ez,zd,fun _ => Iff.rfl⟩)
  exact sd_negative_cancel p ab aa ba cd zz

#print axioms sd_negative_cancel
#print axioms sd_negative_cell
#print axioms sd_negative_axis
#print axioms sd_negative_history
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
