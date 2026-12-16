import EdgeEntry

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

namespace Common
open EdgeTest
open Driven
open ActionFrame (Active Focus Branches finite_branches single active_frame local_return of_function again twin_step)
open SymReturn
open ExtensionTest
open OrbitTest
open SymmetryTest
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

variable {F : X → X → X}


/- The double of the unit cannot square to the unit. The two
   possibilities force either 1=0 or a self-incidence at (1,1). -/
theorem double_not_unit (p : Spine Q e f o) (anc : Anchor Q e)
    (two : Plus Q e f e e t) : ¬ Times Q e f t t e := by
  intro tt
  have re : Radial Q e e := .inl rfl
  rcases square_choices p tt with eq|half
  · subst t
    exact p.unit ((Seed.moves p.incidence p.moves).cancel p.origin two
      ((Seed.moves p.incidence p.moves).plus_zero re p.origin) ▸ p.origin)
  have et := (anchor_edge p.incidence p.moves anc two.1).mpr
    ⟨_,p.origin,half_plus p re half⟩
  obtain ⟨z,grid⟩ := p.incidence.make p.moves re re
  have one := p.unit_left re
  have ad := adjoint_unit p
  exact Polar.clean p anc z ((evaluate_form p grid grid ad ad one one two).mpr et)

/- For a pair of incident scalars the doubles cannot also be
   incident. Moving one factor across the pairing would multiply
   the first scalar by four while preserving its unique partner. -/
theorem double_excludes (d : DualTests Q e f o) (xy : Q x y)
    (xx : Plus Q e f x x u) (yy : Plus Q e f y y v) : ¬ Q u v := by
  intro uv
  have p := d.1.geometry.spine
  have a := d.1.geometry.anchor
  have ab : Abelian Q e f := dilation_order p a d.2
  have ops := Seed.moves p.incidence p.moves
  have re : Radial Q e e := .inl rfl
  obtain ⟨t,two⟩ := ops.sum_exists p.origin re re
  have twice {b c : X} (bc : Plus Q e f b b c) : Times Q e f b t c := by
    have rb := ((p.incidence.projective_plus p.moves _ _ _).mpr bc).1
    obtain ⟨_,bt⟩ := p.product rb two.1
    exact ops.single p.origin (p.left_dist two (p.unit_right rb) (p.unit_right rb) bt) bc ▸ bt
  have xt := twice xx
  have yt := twice yy
  have rx := (product_axes xt).1
  have ry := (product_axes yt).1
  obtain ⟨z,zt⟩ := p.product xx.1 two.1
  have atwo := (adjoint_unit p).add p (adjoint_unit p) two two
  have zy := (adjoint_evaluate p atwo zt yt).mp uv
  have zx := Marks.unique d ry (product_axis zt) rx
    (.inl (p.symmetric zy)) (.inl (p.symmetric xy))
  obtain ⟨_,tt⟩ := p.product two.1 two.1
  have prod := p.associate tt (ab xt) (ab zt)
  have nx : ¬ Origin Q x := fun h => h _ xy
  have eq := p.cancel_right nx (zx ▸ prod) (p.unit_left rx)
  exact double_not_unit p a two (eq ▸ tt)

/- If a correspondence ever moves an axial point to a neighbour
   then its double has the same two alternatives. Neither is possible. -/
theorem fixed_or_edge (r : ReturnsAt K e f o) (g : Corresponds D K K)
    (h : ∀ {x y}, Radial (Links K) e x → D x y → x=y ∨ Links K x y) :
    ∀ {x y}, Radial (Links K) e x → D x y → x=y := by
  intro x y rx dx
  rcases h rx dx with eq|edge
  · exact eq
  have p := r.spine
  have d := r.source.diagonal.tests
  obtain ⟨b,de⟩ := (SymmetryTest.graph_iff r).mp g
  have ry := push_radial p b de dx rx
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨u,xx⟩ := ops.sum_exists p.origin rx rx
  obtain ⟨v,du⟩ := b.left u
  have plus := p.incidence.projective_plus p.moves
  have yy := (plus y y v).mp ((carry_plus p p b de dx dx du).mp ((plus x x u).mpr xx))
  rcases h xx.1 du with eq|uv
  · have re : Radial (Links K) e e := .inl rfl
    obtain ⟨t,two⟩ := ops.sum_exists p.origin re re
    have nt : ¬ Origin (Links K) t := fun z => p.not_two ⟨_,z,two⟩
    have twice {w : X} (ww : Plus (Links K) e f w w u) : Times (Links K) e f w t u := by
      have rw := ((plus _ _ _).mpr ww).1
      obtain ⟨_,wt⟩ := p.product rw two.1
      exact ops.single p.origin (p.left_dist two (p.unit_right rw) (p.unit_right rw) wt) ww ▸ wt
    exact p.cancel_right nt (twice xx) (twice (eq.symm ▸ yy))
  exact (double_excludes d edge xx yy uv).elim

#print axioms double_not_unit
#print axioms double_excludes
#print axioms fixed_or_edge

end Common
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
