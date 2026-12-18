import RHCubeFormula

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {S : X → Prop} {h : X}

/-- The determinant recursion along the actual covers. Start with the
    empty determinant 1 and no correction. Carry the preceding norm
    times the preceding determinant as the second coordinate. The
    present norm is read from the ratio of the two cell multipliers. -/
def ContinuantPath (Q : X → X → Prop) (e o : X) (S : X → Prop)
    (K L : X → X → X → Prop) (z b y j : X) : Prop :=
  ∀ A : X → X → X → Prop, A e e o →
    (∀ q b u d t r m a c x v k, A q u d → CellStep Q e o S K L q b t r →
      am_mul Q e o m r t → IntrinsicSum Q m z a → IntrinsicSum Q a e c →
      am_mul Q e o c u x → IntrinsicSum Q v d x → am_mul Q e o m u k → A b v k) →
    A b y j

theorem packet_continuant (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (path : Packet Q e o S K L z e b y j) :
    ∃ Y J D, am_mul Q e o b y Y ∧ am_mul Q e o b j J ∧
      IntrinsicSum Q D J Y ∧ ContinuantPath Q e o S K L z b Y D := by
  refine path (fun q u h => ∃ U H d, am_mul Q e o q u U ∧ am_mul Q e o q h H ∧
    IntrinsicSum Q d H U ∧ ContinuantPath Q e o S K L z q U d) ?_ ?_
  · exact ⟨e,e,o,am_one_left,am_one_left,((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1,
      fun _ init _ => init⟩
  rintro q u h b v k ⟨U,H,d,qu,qh,dh,prev⟩ step
  obtain ⟨t,r,_,_,_,edge,_⟩ := id step
  obtain ⟨p,hp,pq,pt,pr⟩ := cell_multipliers w pin hi eq k' l' edge
  obtain ⟨m,pn,_⟩ := gaussian_norm w hi hp.1
  obtain ⟨_,tb,_⟩ := am_total w (am_star_axis w (am_star_rev w pt)) b
  obtain ⟨_,_,_,_,_,_,qx,_⟩ := id edge.2.2
  have nq := fun h => am_one_live w ((am_zero w qx).mpr (.inl h))
  have mr := (prime_returns w hi hp ((eq q).mp edge.1) nq pq pt pr pn tb).2.2.1
  obtain ⟨V,J,bv,bj,scaled⟩ := packet_normalize w pin hi eq k' l' hp pn pq qu qh step
  obtain ⟨_,a,c,rc,ma,ac⟩ := continuant_coefficient w scaled
  obtain ⟨x,cu,_⟩ := am_total w rc U
  have vx := continuant_step w ma ac dh scaled cu
  obtain ⟨_,D,_,_,mu,dj⟩ := scaled
  exact ⟨V,J,D,bv,bj,dj,fun A init next =>
    next q b U d t r m a c x V D (prev A init next) edge mr ma ac cu vx mu⟩

#print axioms packet_continuant
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
