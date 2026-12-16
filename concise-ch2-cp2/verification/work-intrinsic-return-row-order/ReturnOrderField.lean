import ReturnOrderUnique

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
/-- The fixed part is closed under both operations and both inverses. -/
theorem ro_subfield (w : rw_marked Q e o f M D P)
    (sx : am_star Q e o x x) (sy : am_star Q e o y y) :
    (∃ z, am_star Q e o z z ∧ IntrinsicSum Q x y z) ∧
    (∃ z, am_star Q e o z z ∧ IntrinsicSum Q y z x) ∧
    (∃ z, am_star Q e o z z ∧ am_mul Q e o x y z) ∧
    (¬ SameRow Q x o → ∃ z, am_star Q e o z z ∧ am_mul Q e o x z e ∧ am_mul Q e o z x e) := by
  have rx := am_star_axis w sx
  have ry := am_star_axis w sy
  obtain ⟨a,s⟩ := (an_group w).reversible.total x y
  obtain ⟨b,t⟩ := (an_group w).reversible.onto y x
  obtain ⟨c,m,_⟩ := am_total w rx y
  refine ⟨⟨a,ap_star_add w sx sy s s,s⟩,⟨b,ro_difference w sy sx t,t⟩,
    ⟨c,am_anti w sx sy m (ah_reverse w ry m),m⟩,?_⟩
  intro n
  obtain ⟨u,ru,_,_,xu,ux,_⟩ := am_inverse w rx n
  exact ⟨u,ro_inv_fixed w sx xu ru,xu,ux⟩

theorem ro_root (w : rw_marked Q e o f M D P) (sa : ro_real_square Q e o a) :
    ∃ x, ro_real_square Q e o x ∧ am_mul Q e o x x a ∧
      ∀ y, ro_real_square Q e o y → am_mul Q e o y y a → SameRow Q y x := by
  have root {x} (xx : am_mul Q e o x x a) (sx : ro_real_square Q e o x)
      (y : X) (sy : ro_real_square Q e o y) (yy : am_mul Q e o y y a) :
      SameRow Q y x := by
    rcases rr_square_split w yy xx with h|h
    · exact h
    obtain ⟨yo,xo⟩ := ro_proper w sy sx h
    exact am_trans yo (am_rev xo)
  obtain ⟨b,p,m⟩ := sa
  rcases rr_sign w p with h|⟨d,h,t⟩
  · exact ⟨b,h,m,root m h⟩
  have dd := ro_neg_square w t m (am_star_axis w (ro_self w h))
  exact ⟨d,h,dd,root dd h⟩

/-- Applying an order to the entire scalar axis would make the squares
    of the unit and its quarter turn positive, though they sum to zero. -/
theorem ro_no_full (w : rw_marked Q e o f M D P)
    (no : ¬ S o)
    (sq : ∀ {a b}, am_mul Q e o a a b → ¬ SameRow Q a o → S b)
    (add : ∀ {a b c}, S a → S b → IntrinsicSum Q a b c → S c) : False := by
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  obtain ⟨i,j,_,_,ii,_,ij,_⟩ := an_quarter w en
  have ni : ¬ SameRow Q i o := fun h => am_one_live w ((am_zero w ij).mpr (.inl h))
  exact no (add (sq am_one_left (am_one_live w)) (sq ii ni) en)

theorem ro_from_rows (h : Concise.ContactInput.rows Q) :
    ∃ e o f M D P, rw_marked Q e o f M D P ∧
      ro_less Q e o o e ∧
      (∀ x, Aligned Q e x → ∃ y, Aligned Q e y ∧ am_mul Q e o y y x) ∧
      (∀ x, ro_real_square Q e o x ↔ SameRow Q x o ∨ ro_less Q e o o x) ∧
      (∀ x, ro_real_square Q e o x →
        ∃ y, ro_real_square Q e o y ∧ am_mul Q e o y y x ∧
          ∀ z, ro_real_square Q e o z → am_mul Q e o z z x → SameRow Q z y) ∧
      (∀ x y, am_star Q e o x x → am_star Q e o y y →
        SameRow Q x y ∨ ro_less Q e o x y ∨ ro_less Q e o y x) ∧
      (∀ x y, ro_less Q e o x y → ¬ SameRow Q x y) ∧
      (∀ x y z, ro_less Q e o x y → ro_less Q e o y z → ro_less Q e o x z) ∧
      (∀ x y, am_star Q e o x x → ro_less Q e o x y →
        ∃ z, am_star Q e o z z ∧ ro_less Q e o x z ∧ ro_less Q e o z y) ∧
      (∀ a x y u v, IntrinsicSum Q a x u → IntrinsicSum Q a y v →
        (ro_less Q e o x y ↔ ro_less Q e o u v)) ∧
      (∀ a x y u v, ro_positive Q e o a → am_mul Q e o a x u → am_mul Q e o a y v →
        (ro_less Q e o x y ↔ ro_less Q e o u v)) ∧
      ∀ S : X → Prop, ¬ S o →
        (∀ {a}, am_star Q e o a a → ¬ SameRow Q a o →
          S a ∨ ∃ b, am_star Q e o b b ∧ S b ∧ IntrinsicSum Q a b o) →
        (∀ {a b c}, S a → S b → IntrinsicSum Q a b c → S c) →
        (∀ {a b c}, S a → S b → am_mul Q e o a b c → S c) →
        ∀ x, am_star Q e o x x → (S x ↔ ro_positive Q e o x) := by
  obtain ⟨e,o,f,M,D,P,w⟩ := rw_literal.mp h
  exact ⟨e,o,f,M,D,P,w,(ro_pos_iff w).mp (ro_unit w),
    fun _ => rr_root w,fun _ => ro_nonnegative w,fun _ => ro_root w,
    fun _ _ => ro_total w,fun _ _ => ro_strict w,fun _ _ _ => ro_trans w,
    fun _ _ => ro_dense w,fun _ _ _ _ _ => ro_translate w,fun _ _ _ _ _ => ro_dilate w,
    fun _ n s a m _ => ro_force w n s a m⟩

#print axioms ro_subfield
#print axioms ro_root
#print axioms ro_no_full
#print axioms ro_from_rows
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
