import RHWeakEdge
import RHResidualRoot

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}

variable {A B C E G H I J N U V W Y Z : X}

variable {B₁ B₂ B₃ : X → X → X → Prop}
variable {ξ η μ ν α β γ δ : X}
variable {T T' : X → X → (X → X → X → Prop) → Prop}

/-- Append an edge to a family of forms. Only the vertex value and
    the test value are identified at the join. -/
def AppendEdge (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (d p : X) (T : X → X → (X → X → X → Prop) → Prop)
    (x y : X) (B : X → X → X → Prop) :=
  ∃ u F, Aligned Q e u ∧ T x u F ∧ B = JoinForm Q F (WeakEdge Q e o K L d p u y)

/-- All nonempty strings of immediate inclusions. The quotient p is
    measured by p q = b. No update, boundary data, or trace occurs. -/
def WeakString (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (i d q : X) (T : X → X → (X → X → X → Prop) → Prop) : Prop :=
  ∀ C : X → (X → X → (X → X → X → Prop) → Prop) → Prop,
    (∀ p b, CoverStep Q e (Gaussian Q e o i) e b → am_mul Q e o p e b →
      C b (fun x y B => B = WeakEdge Q e o K L d p x y)) →
    (∀ a T p b, C a T → CoverStep Q e (Gaussian Q e o i) a b →
      am_mul Q e o p a b → C b (AppendEdge Q e o K L d p T)) →
    C q T

/-- Zero-endpoint trial and test on the repeated interval. Detect
    exactly the modes visible at the shared vertex. -/
def JoinedMode (Q : X → X → Prop) (e o : X)
    (T : X → X → (X → X → X → Prop) → Prop) : Prop :=
  ∃ x y F G, Aligned Q e x ∧ Aligned Q e y ∧ ¬ SameRow Q x o ∧ SameRow Q y o ∧
    T o x F ∧ T x y G ∧ StationaryForm Q o (JoinForm Q F G)

/-- Totality and the representation of every stationary trial. -/
def RegularForm (Q : X → X → Prop) (e o : X) (B : X → X → X → Prop) : Prop :=
  B o o o ∧ (∀ ξ η, ∃ t, B ξ η t) ∧
    (StationaryForm Q o B → ∃ h j, Aligned Q e h ∧ Aligned Q e j ∧ BoundaryRead Q e o B h j)

theorem regular_glue (w : rw_marked Q e o f M D P)
    (a : RegularForm Q e o B₁) (b : RegularForm Q e o B₂) :
    RegularForm Q e o (JoinForm Q B₁ B₂) := by
  have grp := an_group w
  refine ⟨⟨o,o,o,a.1,b.1,(grp.reversible.toProbeSum.zero (ra_origin w) o).1⟩,?_,?_⟩
  · intro ξ η
    obtain ⟨u,left⟩ := a.2.1 ξ o
    obtain ⟨v,right⟩ := b.2.1 o η
    obtain ⟨t,uv⟩ := grp.reversible.toProbeSum.total u v
    exact ⟨t,o,u,v,left,right,uv⟩
  intro closed
  obtain ⟨one,two⟩ := boundary_parts w a.1 b.1 closed
  obtain ⟨h,j,rh,rj,left⟩ := a.2.2 one
  obtain ⟨v,k,rv,rk,right⟩ := b.2.2 two
  have jv := boundary_match w rj rv left right a.2.1 b.2.1 closed
  exact ⟨h,k,rh,rk,boundary_glue w (boundary_move w left am_refl jv) right⟩

theorem boundary_split (w : rw_marked Q e o f M D P)
    (a : RegularForm Q e o B₁) (b : RegularForm Q e o B₂)
    (rh : Aligned Q e h) (rk : Aligned Q e k)
    (read : BoundaryRead Q e o (JoinForm Q B₁ B₂) h k) :
    ∃ j, Aligned Q e j ∧ BoundaryRead Q e o B₁ h j ∧ BoundaryRead Q e o B₂ j k := by
  have closed := boundary_stationary w read
  obtain ⟨one,two⟩ := boundary_parts w a.1 b.1 closed
  obtain ⟨x,j,rx,rj,left⟩ := a.2.2 one
  obtain ⟨v,y,rv,ry,right⟩ := b.2.2 two
  have jv := boundary_match w rj rv left right a.2.1 b.2.1 closed
  have r := boundary_move w right (am_rev jv) am_refl
  obtain ⟨xh,yk⟩ := boundary_unique w rx ry rh rk (regular_glue w a b).2.1
    (boundary_glue w left r) read
  exact ⟨j,rj,boundary_move w left xh am_refl,boundary_move w r am_refl yk⟩

theorem edge_regular (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (dd : am_mul Q e o d d z) (rp : Aligned Q e p)
    (ax : Aligned Q e x) (ay : Aligned Q e y) :
    RegularForm Q e o (WeakEdge Q e o K L d p x y) :=
  let tests := weak_edge_tests w k' l' dd rp x y
  ⟨tests.1,tests.2,fun _ => weak_edge_boundary w k' l' dd rp ax ay⟩

theorem string_regular (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (dd : am_mul Q e o d d z) (path : WeakString Q e o K L i d q T)
    (ax : Aligned Q e x) (ay : Aligned Q e y) (trial : T x y B₁) :
    RegularForm Q e o B₁ := by
  refine path (fun _ T => ∀ x y B, Aligned Q e x → Aligned Q e y → T x y B →
    RegularForm Q e o B) ?_ ?_ x y B₁ ax ay trial
  · rintro p b _ pe x y _ ax ay rfl
    exact edge_regular w k' l' dd (ad_axis w pe) ax ay
  rintro a U p b ih _ pa x y _ ax ay ⟨u,F,ru,fst,rfl⟩
  exact regular_glue w (ih x u F ax ru fst) (edge_regular w k' l' dd (ad_axis w pa) ru ay)

/-- Every prescribed input and incoming boundary functional has a
    realization. Solve for the outgoing discrepancy using p ≠ 0. -/
theorem edge_realize (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (dd : am_mul Q e o d d z) (rp : Aligned Q e p) (np : ¬ SameRow Q p o)
    (ax : Aligned Q e x) (rh : Aligned Q e h) :
    ∃ y j, Aligned Q e y ∧ Aligned Q e j ∧ BoundaryRead Q e o (WeakEdge Q e o K L d p x y) h j := by
  obtain ⟨r,rr,pr,_⟩ := am_star_total w rp
  obtain ⟨u,rx,_⟩ := am_total w rr x
  obtain ⟨a,zx,_⟩ := am_total w (am_closed w dd (ad_axis w dd)) x
  obtain ⟨b,rb,ha,_⟩ := ah_sum w rh (am_closed w zx ax)
  obtain ⟨v,rv,_,_,pv,_⟩ := am_inverse w rp np
  obtain ⟨j,vb,_⟩ := am_total w rv b
  obtain ⟨l,pj,_⟩ := am_total w rp j
  have eq := am_congr w (am_compose w pv vb pj) am_one_left am_refl am_refl
  have rj := am_closed w vb rb
  obtain ⟨y,ry,uj,_⟩ := ah_sum w (am_closed w rx ax) rj
  exact ⟨y,j,ry,rj,weak_edge_read w k' l' dd pr rx uj zx (am_move w pj am_refl am_refl eq) ha⟩

#print axioms AppendEdge
#print axioms WeakString
#print axioms JoinedMode
#print axioms RegularForm
#print axioms regular_glue
#print axioms boundary_split
#print axioms edge_regular
#print axioms string_regular
#print axioms edge_realize
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
