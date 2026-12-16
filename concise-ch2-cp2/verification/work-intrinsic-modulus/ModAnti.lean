import ModNative

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RootCell
open Seed Direction Generation Continuity AreaLaw Cycle
open NativeIncidencePlane (Plus)
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
variable {X : Type} {Q : X → X → Prop} {K : X → X → X → Prop}
variable {e f o x u v w z : X}

/-- The two orders of exchange and quarter turn differ by a half turn.
    All intermediate points can be arbitrary representatives of their rows. -/
theorem anticommute (p : Spine Q e f o)
    (xu : Cycle.Exchange Q e f x u) (uv : Cycle.Plane Q e f o u v)
    (xw : Cycle.Plane Q e f o x w) (wz : Cycle.Exchange Q e f w z) :
    HalfTurn Q z v := by
  obtain ⟨a,b,c,gx,bc,gw⟩ := xw
  have zu : Cycle.Plane Q e f o z u := ⟨a,c,b,exchange_coords p wz gw,
    (Seed.moves p.incidence p.moves).commute p.origin bc,exchange_coords p xu gx⟩
  exact (plane_square p z v).mp ⟨u,zu,uv⟩

/-- Both nonscalar operators preserve the returned table. Their opposite
    adjoint signs and product law are measured with the same pairing. -/
theorem adjoint_pair (law : ReturnsAt K e f o) :
    let Q := Links K
    let H := Cycle.Exchange Q e f
    let A := Cycle.Plane Q e f o
    H e f ∧ A e f ∧ (¬ ∃ t, ProjectiveScale Q e t e f) ∧
    (∀ x, ∃ u, H x u) ∧ (∀ x, ∃ w, A x w) ∧
    (∀ x y u v t, H x u → H y v → (Projective.pairing Q e u y t ↔ Projective.pairing Q e x v t)) ∧
    (∀ x y u v a b, A x u → A y v → Projective.pairing Q e u y a →
      Projective.pairing Q e x v b → Plus Q e f a b o) ∧
    (∀ x y u v t, H x u → H y v → (K x y t ↔ K u v t)) ∧
    (∀ x y u v t, A x u → A y v → (K x y t ↔ K u v t)) ∧
    ∀ x u v w z, H x u → A u v → A x w → H w z → HalfTurn Q z v := by
  intro Q H A
  have p := (Release.geometry law).1
  exact ⟨(reflection law).2.2.1,(plane_move p).1,plane_nonscalar p,
    exchange_total p,plane_total p,
    fun _ _ _ _ t h k => exchange_adjoint p h k t,
    fun _ _ _ _ _ _ => plane_skew p,
    fun _ _ _ _ t h k => exchange_table law h k t,
    fun _ _ _ _ t h k => plane_kernel law h k t,
    fun _ _ _ _ _ => anticommute p⟩

#print axioms anticommute
#print axioms adjoint_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RootCell
