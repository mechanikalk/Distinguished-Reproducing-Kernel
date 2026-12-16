import DualChartInverse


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

/-- The point weight can be reconstructed from a single diagonal label d. -/
def dc_sixth (Q : X → X → Prop) (e d a : X) :=
  (∃ z c, Projective.star Q e z c ∧ Projective.times Q e z c a) ∧
    ∃ w, Projective.times Q e a a w ∧ Cube Q e w d

theorem dc_sixth_iff (r : ReturnsAt K e f o) (kx : K x x d) :
    dc_sixth (Links K) e d a ↔ dc_root (Links K) e x a := by
  obtain ⟨p,anc,ab,ag⟩ := geometry r
  obtain ⟨v,hx,cv⟩ := (ag _ _ _).mp kx
  have cube : Cube (Links K) e v d := cv
  have mul := p.incidence.projective_times p.moves
  have sq : (∃ z c, Projective.star (Links K) e z c ∧ Projective.times (Links K) e z c a)
      ↔ SquareValue (Links K) e f a :=
    exists_congr fun _ => exists_congr fun _ => and_congr
      ((projective_star_iff p).trans (conjugate_iff p anc)) (mul _ _ _)
  apply Iff.trans _ (dc_root_iff r hx).symm
  constructor
  · rintro ⟨sign,w,aa,cw⟩
    have sa := sq.mp sign
    have prod := (mul _ _ _).mp aa
    have sw := square_product p (unit_central ab) sa sa prod
    obtain ⟨b,xx,add⟩ := hx
    have sv := square_sum p anc (unit_square p) (diagonal_square p anc xx)
      ((p.incidence.projective_plus p.moves _ _ _).mp add)
    obtain ⟨sd,_,nd⟩ := Temperature.diagonal r kx
    have live {k} (c : Cube (Links K) e k d) : ¬ Origin (Links K) k := by
      obtain ⟨_,_,m⟩ := c
      exact (live_factors p m nd).2
    have le := norm_refl p (norm_square_fixed p sd).1
    have eq := norm_antisymm p
      ((Range.cube_order p anc ab sw sv (live cube) cw cube).mp le)
      ((Range.cube_order p anc ab sv sw (live cw) cube cw).mp le)
    exact ⟨sa,eq ▸ prod⟩
  rintro ⟨sa,aa⟩
  exact ⟨sq.mpr sa,v,(mul _ _ _).mpr aa,cube⟩

theorem dc_label (r : ReturnsAt K e f o)
    (g : dc_map (Links K) e x u) (hu : Dual (Links K) e false u u d) :
    dc_sixth (Links K) e d a ↔ dc_root (Links K) e x a :=
  dc_sixth_iff r (((dc_image r g).2 d).mpr hu)

#print axioms dc_sixth
#print axioms dc_sixth_iff
#print axioms dc_label
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
