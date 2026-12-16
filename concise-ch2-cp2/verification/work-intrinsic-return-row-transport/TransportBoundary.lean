import TransportNames
import TransportModels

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

variable {p q r s n g : X}

open Concise.ContactInput

/-- Any comparison respecting the unit, both operations and all scalar
    rows. The reference carrier and its operations are unconstrained. -/
def tn_compare {B : Type} (Q : X → X → Prop) (e o : X)
    (one : B) (add mul : B → B → B) (F : X → B → Prop) :=
  F e one ∧ (∀ x, complexRow Q e x → ∃ y, F x y) ∧
  (∀ y, ∃ x, complexRow Q e x ∧ F x y) ∧
  ∀ x y z i j k, F x i → F y j → F z k →
    (IntrinsicSum Q x y z ↔ add i j = k) ∧ (am_mul Q e o x y z ↔ mul i j = k)

/-- The doubled unit has a cube root on one side exactly when it has
    one on the other. The proof does not call any law of the reference. -/
theorem tn_transfer {B : Type} {one : B} {add mul : B → B → B} {G : X → B → Prop}
    (w : rw_marked Q e o f M D P) (p : tn_compare Q e o one add mul G) :
    tx_root Q e o ↔ ∃ r, mul r (mul r r) = add one one := by
  obtain ⟨unit,front,back,law⟩ := p
  constructor
  · rintro ⟨b,r,s,ee,rr,rs⟩
    obtain ⟨i,ri⟩ := front r ((tn_complex am_refl).mpr (ad_axis w rr))
    obtain ⟨j,sj⟩ := front s ((tn_complex am_refl).mpr (am_closed w rr (ad_axis w rr)))
    obtain ⟨k,bk⟩ := front b ((tn_complex am_refl).mpr (an_sum_axis w am_unit am_unit ee))
    have ii := (law _ _ _ _ _ _ ri ri sj).2.mp rr
    have ij := (law _ _ _ _ _ _ ri sj bk).2.mp rs
    have dbl := (law _ _ _ _ _ _ unit unit bk).1.mp ee
    exact ⟨i,(congrArg (mul i) ii).trans (ij.trans dbl.symm)⟩
  rintro ⟨i,eq⟩
  obtain ⟨r,_,ri⟩ := back i
  obtain ⟨s,_,sj⟩ := back (mul i i)
  obtain ⟨b,_,bk⟩ := back (add one one)
  exact ⟨b,r,s,(law _ _ _ _ _ _ unit unit bk).1.mpr rfl,
    (law _ _ _ _ _ _ ri ri sj).2.mpr rfl,(law _ _ _ _ _ _ ri sj bk).2.mpr eq⟩

theorem tn_coexist :
    ∃ (X Y : Type) (Q : X → X → Prop) (R : Y → Y → Prop) (e o : X) (E O : Y)
      (K L : X → X → X → Prop) (U V : Y → Y → Y → Prop),
      ty_common Q e o K L ∧ tn_components Q e o ∧
      ty_common R E O U V ∧ tn_components R E O ∧
      ¬ ty_twice Q e K ∧ ty_twice R E U ∧
      (∀ F, ¬ ty_map R E O Q e o F) := by
  obtain ⟨X,Y,Q,R,e,o,_,_,_,_,E,O,_,_,_,_,w,n,miss,hit⟩ := tx_pair
  exact ⟨X,Y,Q,R,e,o,E,O,_,_,_,_,ty_build w,tn_build w,ty_build n,tn_build n,
    fun p => miss ((ty_visible w (tl_pair w)).mp p),(ty_visible n (tl_pair n)).mpr hit,
    fun _ h => miss (ty_send n h hit)⟩

/-- No single choice of external carrier and operations can represent
    all the scalar lines in this class of solutions. This leaves open
    identification of particular solutions with particular references. -/
theorem tn_obstruction (B : Type) (one : B) (add mul : B → B → B) :
    ¬ ∀ (X : Type) (Q : X → X → Prop) e o K L,
      ty_common Q e o K L → tn_components Q e o → ∃ F, tn_compare Q e o one add mul F := by
  intro all
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,w,n,miss,hit⟩ := tx_pair
  obtain ⟨_,first⟩ := all _ _ _ _ _ _ (ty_build w) (tn_build w)
  obtain ⟨_,second⟩ := all _ _ _ _ _ _ (ty_build n) (tn_build n)
  exact miss ((tn_transfer w first).mpr ((tn_transfer n second).mp hit))

#print axioms tn_compare
#print axioms tn_transfer
#print axioms tn_coexist
#print axioms tn_obstruction
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
