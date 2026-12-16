import SignedRawProduct
import SignedGroupReflection

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open EdgeTest Positive ScriptSign ReversalAxis

/-- Equal pairings give the very same sets of output names on both
    faces. This implication also holds at the reciprocal zero. -/
theorem hs_raw_read (w : rw_marked Q e o f M D P)
    (xy : ap_value Q e o x y q) (uv : ap_value Q e o u v q) (z : X) :
    (ac_compact Q e o x y z → ac_compact Q e o u v z) ∧
    (ac_partner Q e o x y z → ac_partner Q e o u v z) := by
  have move {t : X} (h : ap_value Q e o x y t) : ap_value Q e o u v t :=
    ap_compat w uv am_refl am_refl (ap_unique w xy h)
  constructor
  · rintro ⟨a,h,g⟩
    exact ⟨a,move h,g⟩
  rintro ⟨a,b,c,h,g,p,r⟩
  exact ⟨a,b,c,move h,g,p,r⟩

/-- A common multiplier in the second slot preserves the comparison.
    The multiplier may be zero and need not be self-adjoint. -/
theorem hs_raw_scale (w : rw_marked Q e o f M D P)
    (xy : ap_value Q e o x y q) (uv : ap_value Q e o u v q)
    (yj : am_mul Q e o a y j) (vk : am_mul Q e o a v k) :
    ∃ r, ap_value Q e o x j r ∧ ap_value Q e o u k r := by
  obtain ⟨b,rb,ab,_⟩ := am_star_total w (ad_axis w yj)
  obtain ⟨r,bq,_⟩ := am_total w rb q
  exact ⟨r,aq_second w xy ab yj bq,aq_second w uv ab vk bq⟩

theorem hs_raw_common (w : rw_marked Q e o f M D P)
    (xy : ap_value Q e o x y q) (uv : ap_value Q e o u v q) :
    ∃ z, ac_compact Q e o x y z ∧ ac_compact Q e o u v z := by
  obtain ⟨z,h,_⟩ := ac_shift_total w xy.1
  exact ⟨z,⟨q,xy,h⟩,⟨q,uv,h⟩⟩

/-- On the compact face, agreement against all labelled probes gives
    equality of contact rows. A single output row suffices here. -/
theorem hs_raw_rows (w : rw_marked (Links K) e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact (Links K) e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner (Links K) e o x y z)
    (h : ∀ p q, K x p q ↔ K y p q) : SameRow (Links K) x y := by
  have zero := (hs_links_cells w first second).1
  exact fun t => (zero x t).trans ((h t o).trans (zero y t).symm)

/-- A central motion is allowed to omit aliases from its graph.
    A stabilizer of the unit fixes its image up to contact rows.
    Completing the motion then transports scalar multiples of the unit. -/
theorem hs_raw_central (w : rw_marked (Links K) e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact (Links K) e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner (Links K) e o x y z)
    (g : Transport K R)
    (central : ∀ N, Transport K N → ∀ {x u v a b},
      R x u → N x v → N u a → R v b → ∀ p q, K a p q ↔ K b p q)
    (ek : R e k) :
    Aligned (Links K) e k ∧
      ∀ {y j}, Aligned (Links K) e y → R y j → am_mul (Links K) e o k y j := by
  have sol : rax_solution (Links K) e K L :=
    rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,M,D,P,w,first,second⟩)
  have fixed (T : X → X → Prop) (act : TableAction K T) (ee : T e e) : T k k := by
    obtain ⟨v,kv⟩ := act.total k
    have vk := hs_raw_rows w first second
      (central T ⟨act.total,act.onto,act.compares⟩ ek ee kv ek)
    exact act.respects am_refl ((hs_point_rows w first second v k).2.mp vk) kv
  obtain ⟨a,ak⟩ := (hs_group_line w first second e k).mp fixed
  have rk := am_closed w ak am_unit
  have iso : hs_isometry K R := by
    refine ⟨g.1,?_⟩
    intro x y u v xu yv
    obtain ⟨z,h,_⟩ := (ac_total w x y).1
    have kxy := (first x y z).mpr h
    exact ⟨z,kxy,(g.2.2 xu yv z).mp kxy⟩
  have completed := hs_complete_action (hs_face_of sol).1 iso
  have mul := (hs_action_linear w first second completed).2.2.2
  have includeRow {x y : X} (h : R x y) : Chain R (SameRow (Links K)) x y :=
    ⟨y,h,am_refl⟩
  exact ⟨rk,fun ry yj => aq_comm w (mul (includeRow ek) (includeRow yj) (am_one_right w ry)) rk⟩

#print axioms hs_raw_read
#print axioms hs_raw_scale
#print axioms hs_raw_common
#print axioms hs_raw_rows
#print axioms hs_raw_central
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
