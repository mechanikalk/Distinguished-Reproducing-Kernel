import SignedPathClosure
import NativeAxialSelectionCayley

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Ordered PolarCode
open EdgeTest Positive ScriptSign ReversalAxis

open NativeIncidencePlane (Plus Times)

/-- The difference between a and its adjoint is skew. Both sums
    and differences here are the operations on the marked axis. -/
theorem hs_path_difference (p : Spine Q e f o) (h : Adjoint Q e f a b) :
    ∃ x y, Plus Q e f b x a ∧ Adjoint Q e f x y ∧ Plus Q e f x y o := by
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨x,bx⟩ := ops.solve p.origin h.1 h.radial
  have rx := ((Seed.Incidence.projective_plus p.incidence p.moves _ _ _).mpr bx).2.1
  obtain ⟨y,adj⟩ := adjoint_exists p rx
  obtain ⟨s,ay⟩ := ops.sum_exists p.origin h.radial adj.1
  have sb := adjoint_unique p ((h.reverse p).add p adj bx ay) h
  subst s
  obtain ⟨t,xy⟩ := ops.sum_exists p.origin rx adj.1
  have tz := ops.cancel p.origin (add_chain p bx xy ay) (PencilMoves.plus_zero ops h.1 p.origin)
  exact ⟨x,y,bx,adj,tz ▸ xy⟩

/-- Compute a unit from the comparison itself. If the unit is
    self-adjoint then it interchanges 1+x and 1-x, fixing their
    nonzero sum. It must be 1, and hence the difference x vanishes. -/
theorem hs_path_cayley (p : Spine Q e f o) (h : Adjoint Q e f a b) :
    ∃ c, UnitFactor Q e f c ∧ (Adjoint Q e f c c → a=b) := by
  have ops := Seed.moves p.incidence p.moves
  have re : Radial Q e e := .inl rfl
  obtain ⟨x,y,bx,adj,xy⟩ := hs_path_difference p h
  obtain ⟨i,ex⟩ := ops.sum_exists p.origin re adj.radial
  obtain ⟨j,ey⟩ := ops.sum_exists p.origin re adj.1
  obtain ⟨d,two⟩ := ops.sum_exists p.origin re re
  have ij := p.plus_medial ex ey two xy (PencilMoves.plus_zero ops two.1 p.origin)
  have live : ¬ Origin Q d := fun z => Spine.not_two p ⟨_,z,two⟩
  have star := (adjoint_unit p).add p adj ex ey
  have off {u v : X} (uv : Plus Q e f u v d) (conj : Adjoint Q e f u v) :
      ¬ Origin Q u := by
    intro bad
    obtain rfl := p.pin bad
    obtain rfl := adjoint_unique p conj (adjoint_zero p)
    have oz : Plus Q e f o o o := PencilMoves.plus_zero ops (PencilMoves.zero_axis p.origin) p.origin
    exact live (ops.single p.origin oz uv ▸ p.origin)
  have ni := off ij star
  have nj := off (ops.commute p.origin ij) (star.reverse p)
  have one : CommutesAt Q e f i e := ⟨_,p.unit_right ex.1,p.unit_left ex.1⟩
  obtain ⟨_,ii⟩ := p.product ex.1 ex.1
  have comm := commute_remainder p ij ⟨_,ii,ii⟩ (cayley_sum p two one one)
  obtain ⟨c,rc,ic,_⟩ := p.divide_left ex.1 ni ey.1
  obtain ⟨ci,unit⟩ := cayley_mate p star ni nj comm ic
  refine ⟨c,unit,?_⟩
  intro fixed
  obtain ⟨v,cv⟩ := p.product rc ey.1
  have vi := adjoint_unique p (star.product p fixed ic cv) (star.reverse p)
  subst v
  obtain ⟨w,cw⟩ := p.product rc two.1
  have wd := ops.single p.origin (Spine.left_dist p ij ci cv cw) (ops.commute p.origin ij)
  subst w
  have ce := Spine.cancel_right p live cw (p.unit_left two.1)
  subst c
  have ji := p.incidence.rays.single ci (p.unit_left ex.1)
  subst j
  have yx := ops.cancel p.origin ey ex
  subst y
  have xo := p.pin (p.double_zero ⟨o,p.origin,xy⟩)
  subst x
  exact ops.single p.origin bx (PencilMoves.plus_zero ops h.1 p.origin)

/-- If the original and moved comparisons both agree in the reversed
    order, the original comparison is already self-adjoint. This works
    for the zero pairing without cancelling a zero factor. -/
theorem hs_path_twice (p : Spine Q e f o) (ab : Abelian Q e f)
    (yx : Projective.pairing Q e y x a) (xy : Projective.pairing Q e x y b)
    (unit : UnitFactor Q e f c) (detect : Adjoint Q e f c c → a=b)
    (yj : ProjectiveScale Q e c y j) (vk : ProjectiveScale Q e c v k)
    (old : SameProbes Q x y v u) (moved : SameProbes Q x j k u) : a=b := by
  have star := pair_hermitian p yx xy
  rcases p.split yx.1 with z|live
  · have ao := p.pin z
    subst a
    exact (adjoint_unique p star (adjoint_zero p)).symm
  obtain ⟨l,cl,_⟩ := unit
  obtain ⟨s,cb⟩ := p.product cl.radial xy.1
  obtain ⟨t,ca⟩ := p.product cl.radial yx.1
  have vu := (probe_pair p old b).mp xy
  have ku := scale_pairing_left p vk vu cb
  have jx := scale_pairing_left p yj yx ca
  have uk := (probe_pair p (ro_sign_flip p moved) t).mp jx
  obtain ⟨w,al⟩ := p.product yx.1 cl.1
  have wt := adjoint_unique p (cl.product p (star.reverse p) cb al) (pair_hermitian p ku uk)
  subst w
  have lc := Spine.cancel_right p live (ab al) ca
  exact detect (lc ▸ cl)

#print axioms hs_path_difference
#print axioms hs_path_cayley
#print axioms hs_path_twice
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
