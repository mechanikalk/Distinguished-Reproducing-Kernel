import ReturnOrderStrict
import ReturnOrderParts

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

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}
/-- Negating a scalar leaves its square unchanged. -/
theorem ro_neg_square (w : rw_marked Q e o f M D P) (xy : IntrinsicSum Q x y o)
    (xx : am_mul Q e o x x a) (ry : Aligned Q e y) : am_mul Q e o y y a := by
  obtain ⟨b,m,_⟩ := am_total w ry x
  obtain ⟨c,n,_⟩ := am_total w ry y
  have tx := ad_right w (an_group w) (an_swap w xy) m xx am_zero_left
  have ty := ag_distrib w xy m n (am_zero_right w ry)
  exact am_move w n am_refl am_refl (an_unique w ty tx)

/-- A proposed positive cone on fixed scalars needs only the sign
    alternative, closure under products and sums, and exclusion of zero.
    These are tests on competitors. The row order is constructed first. -/
theorem ro_force (w : rw_marked Q e o f M D P)
    (no : ¬ S o)
    (sign : ∀ {a}, am_star Q e o a a → ¬ SameRow Q a o →
      S a ∨ ∃ b, am_star Q e o b b ∧ S b ∧ IntrinsicSum Q a b o)
    (sum : ∀ {a b c}, S a → S b → IntrinsicSum Q a b c → S c)
    (mul : ∀ {a b c}, S a → S b → am_mul Q e o a b c → S c)
    (fixed : am_star Q e o a a) : S a ↔ ro_positive Q e o a := by
  have pos {u} (p : ro_positive Q e o u) : S u := by
    obtain ⟨⟨x,sx,m⟩,n⟩ := p
    have nx : ¬ SameRow Q x o := fun r => n ((am_zero w m).mpr (.inl r))
    rcases sign sx nx with h|⟨y,sy,h,xy⟩
    · exact mul h h m
    exact mul h h (ro_neg_square w xy m (am_star_axis w sy))
  refine ⟨fun h => ?_,pos⟩
  rcases ro_trichotomy w fixed with z|p|⟨b,p,t⟩
  · have s := ((an_group w).reversible.zero (ra_origin w) o).1
    exact (no (sum h h ((ag_rows w z z am_refl).mpr s))).elim
  · exact p
  exact (no (sum h (pos p) t)).elim

theorem ro_half (w : rw_marked Q e o f M D P) (p : ro_positive Q e o a) :
    ∃ b, ro_positive Q e o b ∧ IntrinsicSum Q b b a := by
  obtain ⟨u,r,ee,_⟩ := ah_sum w am_unit am_unit
  have pu := ro_rise w (ro_unit w).1 (ro_unit w) ee
  obtain ⟨b,rb,s⟩ := ri_half w (am_star_axis w (ro_self w p.1))
  have m := (ri_double w ee).mpr s
  exact ⟨b,⟨ro_quot w pu.1 p.1 pu.2 (ah_reverse w rb m),
    fun h => p.2 ((am_zero w m).mpr (.inr h))⟩,s⟩

theorem ro_dense (w : rw_marked Q e o f M D P) (sx : am_star Q e o x x)
    (lt : ro_less Q e o x y) :
    ∃ z, am_star Q e o z z ∧ ro_less Q e o x z ∧ ro_less Q e o z y := by
  obtain ⟨a,p,t⟩ := lt
  obtain ⟨b,q,bb⟩ := ro_half w p
  obtain ⟨z,s⟩ := (an_group w).reversible.total x b
  obtain ⟨v,k⟩ := (an_group w).reversible.total z b
  exact ⟨z,ap_star_add w sx (ro_self w q.1) s s,⟨b,q,s⟩,
    ⟨b,q,(ag_rows w am_refl am_refl ((an_group w).assoc s bb k t)).mp k⟩⟩

#print axioms ro_neg_square
#print axioms ro_force
#print axioms ro_half
#print axioms ro_dense
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
