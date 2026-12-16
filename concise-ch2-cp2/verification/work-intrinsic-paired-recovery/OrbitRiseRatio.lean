import AxisBranch

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitGrowth
open Seed Direction Generation Continuity AreaLaw
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Radial Plus Times Grid Origin)
open MotionTest Fibres ContactsTest Readings Probes

variable {X : Type} {K : X → X → X → Prop} {e f o : X}


open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open PencilMoves (product_axis zero_axis)
variable {Q : X → X → Prop} {a b c d i j k t u v w x y z : X}
variable {D M N : X → X → Prop}


open ReversalAxis Release
variable {S : X → Prop} {n l : Nat} {d' u' v' x' y' : X}

/-- Adding a fixed scalar to a conjugate pair preserves the asymmetry.
    Its quotient is therefore a nonidentity unit, at every scale. -/
theorem ratio_at (p : Spine Q e f o) (ab : Abelian Q e f) (xy : Adjoint Q e f x y)
    (ne : x≠y) (real : Adjoint Q e f t t) :
    ∃ u v c, Plus Q e f t x u ∧ Plus Q e f t y v ∧ Times Q e f c v u ∧
      UnitFactor Q e f c ∧ c≠e := by
  have op := Seed.moves p.incidence p.moves
  obtain ⟨u,tx⟩ := op.sum_exists p.origin real.radial xy.radial
  obtain ⟨v,ty⟩ := op.sum_exists p.origin real.radial xy.1
  have uv := real.add p xy tx ty
  have apart : u≠v := fun eq => ne (op.cancel p.origin (eq ▸ tx) ty)
  have nu : ¬ Origin Q u := by
    intro zero
    obtain rfl := p.pin zero
    exact apart (adjoint_unique p (adjoint_zero p) uv)
  obtain ⟨c,rc,cv,_⟩ := p.divide_right uv.1 (uv.live p nu) uv.radial
  exact ⟨u,v,c,tx,ty,cv,unit_quotient p ab uv nu cv,
    fun h => apart (p.incidence.rays.single (h ▸ cv) (p.unit_left uv.1))⟩

/-- Read a shift back from one quotient by cancelling the nontrivial
    action. This includes shifts obtained at different stages. -/
theorem ratio_injective (p : Spine Q e f o) (ne : c≠e)
    (tx : Plus Q e f t x u) (ty : Plus Q e f t y v) (cv : Times Q e f c v u)
    (sx : Plus Q e f a x u') (sy : Plus Q e f a y v') (cv' : Times Q e f c v' u') :
    t=a := by
  have op := Seed.moves p.incidence p.moves
  have rt := ((op.vertical p.origin).mpr tx).axes.1
  have ra := ((op.vertical p.origin).mpr sx).axes.1
  obtain ⟨d,add⟩ := op.solve p.origin rt ra
  have rd := ((op.vertical p.origin).mpr add).axes.2.1
  obtain ⟨_,du⟩ := op.sum_exists p.origin rd tx.1
  obtain ⟨_,dv⟩ := op.sum_exists p.origin rd ty.1
  have dt := op.commute p.origin add
  obtain rfl := p.plus_assoc dt tx sx du
  obtain rfl := p.plus_assoc dt ty sy dv
  obtain ⟨_,cd⟩ := p.product (product_axes cv).1 rd
  have sum := p.left_dist dv cd cv cv'
  obtain rfl := op.cancel p.origin (op.commute p.origin du) (op.commute p.origin sum)
  rcases p.split rd with z|nz
  · obtain rfl := p.pin z
    exact op.single p.origin (op.plus_zero rt p.origin) add
  exact False.elim (ne (p.cancel_right nz cd (p.unit_left rd)))

/-- A nontrivial input to an exact motion has a nonzero second coordinate.
    Different multipliers give different rows at every such input. -/
theorem detect (r : ReturnsAt K e f o) (nr : ¬ Radial (Links K) e x)
    (h : TurnSecond (Links K) e f b x u) (g : TurnSecond (Links K) e f c x v)
    (same : SameRow (Links K) u v) : b=c := by
  have p := r.spine
  obtain ⟨a,t,i,gx,m,gu⟩ := h
  obtain ⟨a',t',i',gx',m',gv⟩ := g
  obtain ⟨rfl,rfl⟩ := p.incidence.coords p.moves gx gx' (fun _ => Iff.rfl)
  obtain rfl := p.height gu gv same
  rcases p.split gx.2.1 with z|live
  · obtain rfl := p.pin z
    exact (nr ((p.aligned_axis x).mp ⟨a,gx.1,p.labels (p.row_zero gx.1) gx⟩)).elim
  exact PencilMoves.cancel_factor p.incidence.rays live m m'

theorem row_dec (p : Spine Q e f o) (x y : X) : SameRow Q x y ∨ ¬ SameRow Q x y := by
  obtain ⟨a,b,g⟩ := p.cover x
  obtain ⟨c,d,h⟩ := p.cover y
  rcases scalar_dec p g.1 h.1 with rfl|ne
  · rcases scalar_dec p g.2.1 h.2.1 with rfl|ne
    · exact .inl (p.labels g h)
    exact .inr fun s => ne (p.incidence.coords p.moves g h s).2
  exact .inr fun s => ne (p.incidence.coords p.moves g h s).1

#print axioms ratio_at
#print axioms ratio_injective
#print axioms detect
#print axioms row_dec
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitGrowth
