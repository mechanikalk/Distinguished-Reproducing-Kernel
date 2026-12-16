import ReturnOrderCone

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
variable {Z W : Prop}

/-- The value is a multiplicative idempotent. Read its truth by comparison with the unit. -/
def rbit_read (Q : X → X → Prop) (e o : X) (Z : Prop) (x : X) :=
  am_mul Q e o x x x ∧ (Z ↔ SameRow Q x e)

theorem rbit_classify (w : rw_marked Q e o f M D P) :
    am_mul Q e o x x x ↔ SameRow Q x o ∨ SameRow Q x e := by
  constructor
  · intro h
    rcases ro_cases w x with r|n
    · exact .inl r
    exact .inr ((am_cancel w n h (am_one_right w (ad_axis w h))).mpr am_refl)
  rintro (r|r)
  · exact .inl ⟨r,r⟩
  exact am_move w am_one_left (am_rev r) am_refl am_refl

theorem rbit_zero (w : rw_marked Q e o f M D P) (n : ¬ Z) : rbit_read Q e o Z o :=
  ⟨am_zero_left,fun h => (n h).elim,fun h => (am_one_live w (am_rev h)).elim⟩

theorem rbit_one (h : Z) : rbit_read Q e o Z e := ⟨am_one_left,fun _ => am_refl,fun _ => h⟩

theorem rbit_decide (w : rw_marked Q e o f M D P) (xv : rbit_read Q e o Z x) :
    Z ∨ ¬ Z := by
  rcases (rbit_classify w).mp xv.1 with r|r
  · exact .inr (fun h => am_one_live w (am_trans (am_rev (xv.2.mp h)) r))
  exact .inl (xv.2.mpr r)

theorem rbit_iff (w : rw_marked Q e o f M D P) :
    (∃ x, rbit_read Q e o Z x) ↔ Z ∨ ¬ Z :=
  ⟨fun h => h.elim fun _ p => rbit_decide w p,fun h => h.elim
    (fun p => ⟨e,rbit_one p⟩) (fun p => ⟨o,rbit_zero w p⟩)⟩

theorem rbit_shift (w : rw_marked Q e o f M D P) (xv : rbit_read Q e o Z x)
    (h : W ↔ Z) (r : SameRow Q x y) : rbit_read Q e o W y :=
  ⟨am_move w xv.1 r r r, (h.trans xv.2).trans
    ⟨am_trans (am_rev r),am_trans r⟩⟩

theorem rbit_product (w : rw_marked Q e o f M D P)
    (p : rbit_read Q e o Z x) (q : rbit_read Q e o W y)
    (m : am_mul Q e o x y a) : rbit_read Q e o (Z ∧ W) a := by
  rcases (rbit_classify w).mp p.1 with r|r
  · have no : ¬ (Z ∧ W) := fun h => am_one_live w (am_trans (am_rev (p.2.mp h.1)) r)
    exact rbit_shift w (rbit_zero w no) Iff.rfl (am_rev ((am_zero w m).mpr (.inl r)))
  exact rbit_shift w q ⟨And.right,fun h => ⟨p.2.mpr r,h⟩⟩
    (am_rev (am_congr w m am_one_left r am_refl))

theorem rbit_union (w : rw_marked Q e o f M D P)
    (p : rbit_read Q e o Z x) (q : rbit_read Q e o W y)
    (m : am_mul Q e o x y a) (s : IntrinsicSum Q x y b)
    (t : IntrinsicSum Q a z b) : rbit_read Q e o (Z ∨ W) z := by
  have g := an_group w
  rcases (rbit_classify w).mp p.1 with r|r
  · have no : ¬ Z := fun h => am_one_live w (am_trans (am_rev (p.2.mp h)) r)
    have row := am_trans r (am_rev ((am_zero w m).mpr (.inl r)))
    exact rbit_shift w q ⟨fun h => h.resolve_left no,Or.inr⟩
      (g.cancel ((ag_rows w row am_refl am_refl).mp s) t am_refl)
  have row := am_rev (am_congr w m am_one_left r am_refl)
  exact rbit_shift w p ⟨fun _ => p.2.mpr r,Or.inl⟩
    (g.cancel ((ag_rows w row am_refl am_refl).mp (an_swap w s)) t am_refl)

theorem rbit_binary (w : rw_marked Q e o f M D P)
    (p : rbit_read Q e o Z x) (q : rbit_read Q e o W y) :
    ∃ a b z, am_mul Q e o x y a ∧ IntrinsicSum Q x y b ∧ IntrinsicSum Q a z b ∧
      rbit_read Q e o (Z ∧ W) a ∧ rbit_read Q e o (Z ∨ W) z := by
  obtain ⟨a,m,_⟩ := am_total w (ad_axis w p.1) y
  obtain ⟨b,s⟩ := (an_group w).reversible.total x y
  obtain ⟨z,t⟩ := (an_group w).reversible.onto a b
  exact ⟨a,b,z,m,s,t,rbit_product w p q m,rbit_union w p q m s t⟩

#print axioms rbit_read
#print axioms rbit_classify
#print axioms rbit_zero
#print axioms rbit_one
#print axioms rbit_decide
#print axioms rbit_iff
#print axioms rbit_shift
#print axioms rbit_product
#print axioms rbit_union
#print axioms rbit_binary
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
