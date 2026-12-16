import RayClassify

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RayCycle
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

open NativeIncidencePlane (Same)
open Release
variable {r₁ r₂ q s : X}


/-- A diagonal equal to the first mark's belongs to the first radial
    hull. All nonempty radial fixed states contain the point itself. -/
theorem inside (r : ReturnsAt K e f o) (ke : K e e d) (kx : K x x d) :
    Range.Hull K (Growth.Stage K 1) x ∧ ∀ S, Range.Fixed K S → S x := by
  have he : Growth.Stage K 1 e := .inr ⟨o,o,r.spine.origin,r.spine.origin,r.1.1 o⟩
  have hull : Range.Hull K (Growth.Stage K 1) x :=
    ⟨e,he,d,d,x,x,kx,ke,kx,kx,kx⟩
  exact ⟨hull,fun S fix => Range.contains r fix 1 x hull⟩

/-- Each test alone has witnesses already in the first radial hull.
    Both tests use the same diagonal, the same two operators and
    the same value. No complex structure is required for either. -/
theorem individual_inside (r : ReturnsAt K e f o) :
    let Q := Links K
    let U := Range.Hull K (Growth.Stage K 1)
    ∃ d, K e e d ∧ d ≠ e ∧
      (∃ x z, K x x d ∧ U x ∧ U z ∧ Cycle.Exchange Q e f x z ∧ K x z e) ∧
      (∃ x y z, K x x d ∧ U x ∧ U y ∧ U z ∧ Cycle.Exchange Q e f x z ∧
        Cycle.Plane Q e f o x y ∧ K y z e) := by
  intro Q U
  obtain ⟨d,_,k,_⟩ := rises r e
  obtain ⟨⟨x,z,xx,s,c⟩,⟨u,v,w,uu,h,t,m⟩⟩ := separate_cells r k
  exact ⟨d,k,fun eq => r.spine.unit ((Temperature.ball_compact_unit r k).mp eq),
    ⟨x,z,xx,(inside r k xx).1,(inside r k ((exchange_table r s s d).mp xx)).1,s,c⟩,
    ⟨u,v,w,uu,(inside r k uu).1,(inside r k ((plane_kernel r t t d).mp uu)).1,
      (inside r k ((exchange_table r h h d).mp uu)).1,h,t,m⟩⟩

/-- These are actual points and observations of the solution. The
    shared label is recovered, never supplied as an input. -/
theorem inside_iff (r : ReturnsAt K e f o) :
    (let Q := Links K
     let U := Range.Hull K (Growth.Stage K 1)
     ∃ x z y u a, U x ∧ U z ∧ U y ∧ U u ∧ U a ∧ ¬ Origin Q x ∧
       Cycle.Exchange Q e f x z ∧ Cycle.Plane Q e f o x y ∧ Cycle.Plane Q e f o y u ∧
       K x z a ∧ K y z a ∧ K u z a) ↔ CentreRoots K := by
  constructor
  · rintro ⟨x,z,y,u,a,_,_,_,_,_,nx,s,t,t',k,l,m⟩
    have eq := retain_half r s ((plane_square r.spine x u).mp ⟨_,t,t'⟩) k m
    exact (cell_selection r).mp ⟨x,y,z,nx,s,t,eq ▸ k,eq ▸ l⟩
  intro roots
  obtain ⟨d,ke,ne,_⟩ := individual_inside r
  obtain ⟨x,z,y,u,a,kx,s,t,t',k,l,m⟩ := (old_entry r ke ne).mpr roots
  have eq := retain_half r s ((plane_square r.spine x u).mp ⟨_,t,t'⟩) k m
  subst a
  have ky := (plane_kernel r t t d).mp kx
  exact ⟨x,z,y,u,e,(inside r ke kx).1,(inside r ke ((exchange_table r s s d).mp kx)).1,
    (inside r ke ky).1,(inside r ke ((plane_kernel r t' t' d).mp ky)).1,(inside r ke ke).1,
    fun ox => ne ((Temperature.ball_compact_unit r kx).mpr ox),s,t,t',k,l,m⟩

theorem fixed_states (r : ReturnsAt K e f o) :
    (let Q := Links K
     ∃ x z y u a, (∀ S, Range.Fixed K S → S x ∧ S z ∧ S y ∧ S u ∧ S a) ∧
       ¬ Origin Q x ∧ Cycle.Exchange Q e f x z ∧ Cycle.Plane Q e f o x y ∧
       Cycle.Plane Q e f o y u ∧ K x z a ∧ K y z a ∧ K u z a) ↔ CentreRoots K := by
  constructor
  · rintro ⟨x,z,y,u,a,_,nx,s,t,t',k,l,m⟩
    have eq := retain_half r s ((plane_square r.spine x u).mp ⟨_,t,t'⟩) k m
    exact (cell_selection r).mp ⟨x,y,z,nx,s,t,eq ▸ k,eq ▸ l⟩
  intro roots
  obtain ⟨x,z,y,u,a,hx,hz,hy,hu,ha,w⟩ := (inside_iff r).mpr roots
  refine ⟨x,z,y,u,a,?_,w⟩
  intro S fix
  have step := Range.contains r fix 1
  exact ⟨step x hx,step z hz,step y hy,step u hu,step a ha⟩

#print axioms inside
#print axioms individual_inside
#print axioms inside_iff
#print axioms fixed_states
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RayCycle
