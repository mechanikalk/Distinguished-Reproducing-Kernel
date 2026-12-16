import OrbitRiseSkew
import AxisGrow
import AxisSelect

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

/-- A skew square k has negative norm sign. If k² = 1, the
    positive sign is excluded by anisotropy of the recovered form. -/
theorem skew_square (p : Spine Q e f o) (ij : Adjoint Q e f i j)
    (s : Plus Q e f i j o) (sq : Times Q e f i i k) (kk : Times Q e f k k e) :
    Times Q e f i j e := by
  have op := Seed.moves p.incidence p.moves
  have rk := product_axis sq
  obtain ⟨d,prod⟩ := p.product ij.radial ij.1
  have kd := p.left_dist s sq prod (p.times_zero_right ij.radial)
  obtain ⟨v,add⟩ := op.sum_exists p.origin (.inl rfl) rk
  obtain ⟨_,kv⟩ := p.product rk add.1
  have eq := op.single p.origin (p.left_dist add (p.unit_right rk) kk kv) (op.commute p.origin add)
  rw [eq] at kv
  rcases p.split add.1 with z|nz
  · obtain rfl := p.pin z
    obtain rfl := op.cancel p.origin kd (op.commute p.origin add)
    exact prod
  obtain rfl := p.cancel_right nz kv (p.unit_left add.1)
  exact False.elim (norm_sum_live p (unit_square p) ⟨i,j,ij,prod⟩ p.unit kd p.origin)

/-- One closed four-step path at e and the skew test suffice for
    normalization, preservation of every cell, and four-step return
    at every point. Totality follows from the first step alone. -/
theorem cycle_iff (r : ReturnsAt K e f o) (i : X) :
    let Q := Links K
    let A := TurnExchange Q e f i
    ((∃ b c d, A e b ∧ A b c ∧ A c d ∧ A d e) ∧
      ∀ a b c d u v, A a b → A c d → Projective.pairing Q e b c u →
        Projective.pairing Q e a d v → Plus Q e f u v o) ↔
    ∃ j, Cycle.OrthogonalOutputs K i j := by
  intro Q A
  have p := r.spine
  constructor
  · rintro ⟨⟨b,c,d,eb,bc,cd,de⟩,sk⟩
    obtain ⟨_,_,sc⟩ := show A e b from eb
    obtain ⟨j,ij,s⟩ := (skew_test r i).mpr ⟨turn_total p sc.1,sk⟩
    obtain ⟨k,sq⟩ := p.product ij.radial ij.radial
    have first := scaled_value p (.inl rfl) ((turn_mul r sq e c).mp ⟨b,eb,bc⟩)
    have last := scaled_value p (product_axis first) ((turn_mul r sq c e).mp ⟨d,cd,de⟩)
    obtain rfl := p.incidence.rays.single first (p.unit_right (product_axis sq))
    exact ⟨j,(Cycle.output_iff r).mpr ⟨ij,skew_square p ij s sq last,s⟩⟩
  rintro ⟨j,test⟩
  exact ⟨(exchange_four r test).mpr (fun _ => Iff.rfl),
    ((exchange_operator r).mp ((Cycle.phase_iff r).mp ⟨j,test⟩)).2.2⟩

theorem cycle_global (r : ReturnsAt K e f o) (i : X) :
    let Q := Links K
    let A := TurnExchange Q e f i
    (∃ b c d, A e b ∧ A b c ∧ A c d ∧ A d e) →
    (∀ a b c d u v, A a b → A c d → Projective.pairing Q e b c u →
      Projective.pairing Q e a d v → Plus Q e f u v o) →
    (∀ a, ∃ b, A a b) ∧
    (∀ a b c d u, A a b → A c d → (K a c u ↔ K b d u)) ∧
    (∀ a z, (∃ b, A a b ∧ A b z) ↔ IntrinsicSum Q a z o) ∧
    (∀ a z, (∃ b c d, A a b ∧ A b c ∧ A c d ∧ A d z) ↔ SameRow Q a z) ∧
    ∀ S : X → Prop, Release.Batch S → ∃ M x, Corresponds M K K ∧ Transport K M ∧
       M f x ∧ ∀ w, S w → ¬ SameRow Q x w := by
  intro Q A path sk
  obtain ⟨j,orth⟩ := (cycle_iff r i).mp ⟨path,sk⟩
  obtain ⟨h,t,_⟩ := (exchange_operator r).mp ((Cycle.phase_iff r).mp ⟨j,orth⟩)
  exact ⟨h,t,fun _ _ => exchange_twice r orth,fun _ _ => exchange_four r orth,
    (grows_iff r).mpr ⟨i,j,((Cycle.output_iff r).mp orth).1,(Cycle.orientations r orth).1⟩⟩

/-- No new growth rule is introduced. The old two-step condition
    splits into unrestricted growth and exactly the fixed-root test. -/
theorem split_iff (r : ReturnsAt K e f o) :
    (∀ S : X → Prop, Release.Batch S → (∃ y, S y) →
      (∀ y, S y → ∃ D, Corresponds D K K ∧ Transport K D ∧ D f y) →
      ∃ M x y, Corresponds M K K ∧ Transport K M ∧ M f x ∧ M x y ∧ S y ∧
        ∀ w, S w → ¬ SameRow (Links K) x w) ↔
    FixedRoots (Links K) e f ∧
    (∀ S : X → Prop, Release.Batch S → ∃ M x, Corresponds M K K ∧ Transport K M ∧
       M f x ∧ ∀ w, S w → ¬ SameRow (Links K) x w) := by
  apply ((growth_iff r).trans (steps_selection r)).trans
  constructor
  · rintro ⟨roots,i,j,test⟩
    exact ⟨roots,(grows_iff r).mpr ⟨i,j,((Cycle.output_iff r).mp test).1,
      (Cycle.orientations r test).1⟩⟩
  rintro ⟨roots,grow⟩
  obtain ⟨_,_,i,ni,all,sk⟩ := (pair_iff r).mp grow
  obtain ⟨d,_,norm,_,_,_,iff⟩ := one_norm r ni all sk
  obtain ⟨j,ij,_⟩ := (skew_test r i).mpr ⟨all,sk⟩
  obtain ⟨b,ijb⟩ := r.spine.product ij.radial ij.1
  obtain rfl := pair_unique r.spine norm (line_pair r.spine ij.radial ij ijb)
  exact ⟨roots,iff.mp (roots _ ⟨i,j,ij,ijb⟩)⟩

#print axioms skew_square
#print axioms cycle_iff
#print axioms cycle_global
#print axioms split_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitGrowth
