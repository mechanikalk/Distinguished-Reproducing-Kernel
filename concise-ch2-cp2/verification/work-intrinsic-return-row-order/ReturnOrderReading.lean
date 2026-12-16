import ReturnOrderBits
import ReturnArithmeticRegister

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

theorem rbit_blank (w : rw_marked Q e o f M D P)
    (h : Equivalent Q N ∨ Equivalent (po_flip Q o) N) :
    Origin N x ↔ SameRow Q x o := by
  rcases h with eq|eq
  · exact (eq.origin x).symm.trans (am_is_zero w)
  have p : Origin (po_flip Q o) x ↔ Origin Q x := by
    constructor
    · intro empty y hit
      obtain ⟨v,_,vy⟩ := (an_group w).inverse y
      exact empty v ⟨y,vy,hit⟩
    exact fun emp _ ⟨_,_,t⟩ => emp _ t
  exact (eq.origin x).symm.trans (p.trans (am_is_zero w))

theorem rbit_alias (w : rw_marked Q e o f M D P) (r : SameRow Q x e) :
    ac_compact Q e o o o x ∧ ac_partner Q e o o o x := by
  have z := (an_group w).reversible.zero (ra_origin w)
  have step {a} (h : SameRow Q e a) : ac_shift Q e o o a :=
    ⟨e,e,(z e).2,am_one_left,am_move w am_one_left am_refl am_refl h⟩
  exact ⟨⟨o,ap_zero w o,step (am_rev r)⟩,⟨o,o,e,ap_zero w o,(z o).1,step am_refl,
    .inr (am_move w am_one_left am_refl (am_rev r) am_refl)⟩⟩

theorem rbit_label (w : rw_marked Q e o f M D P)
    (h : Equivalent Q (Links K) ∨ Equivalent (po_flip Q o) (Links K))
    (unit : ∀ {x}, SameRow Q x e → K o o x)
    (unique : ∀ {z y}, K z z y → SameRow Q z o → SameRow Q y e) :
    ReadsBit K Z x ↔ rbit_read Q e o Z x := by
  have one : AtUnit K x ↔ SameRow Q x e :=
    ⟨fun ⟨_,empty,t⟩ => unique t ((rbit_blank w h).mp empty),
      fun r => ⟨o,(rbit_blank w h).mpr am_refl,unit r⟩⟩
  have bit : AtBit K x ↔ am_mul Q e o x x x :=
    Iff.trans ⟨fun hh => hh.imp (rbit_blank w h).mp one.mp,
      fun hh => hh.imp (rbit_blank w h).mpr one.mpr⟩ (rbit_classify w).symm
  exact ⟨fun h => ⟨bit.mp h.1,h.2.trans one⟩,fun h => ⟨bit.mpr h.1,h.2.trans one.symm⟩⟩

theorem rbit_both (w : rw_marked Q e o f M D P)
    (k : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    (ReadsBit K Z x ↔ rbit_read Q e o Z x) ∧
    (ReadsBit L Z x ↔ rbit_read Q e o Z x) := by
  have p := au_pair w k l
  have ku {x} (r : SameRow Q x e) := (k _ _ _).mpr (rbit_alias w r).1
  have lu {x} (r : SameRow Q x e) := (l _ _ _).mpr (rbit_alias w r).2
  have z {x} (r : SameRow Q x o) := ac_unit w (ap_null w ((am_is_zero w).mpr r) x)
  exact ⟨rbit_label w (p.imp And.left And.right) ku (fun h r =>
    ac_compact_unique w ((k _ _ _).mp h) (z r).1),
    rbit_label w (p.elim (fun h => .inr h.2) (fun h => .inl h.1)) lu (fun h r =>
      ac_partner_unique w ((l _ _ _).mp h) (z r).2)⟩

#print axioms rbit_blank
#print axioms rbit_alias
#print axioms rbit_label
#print axioms rbit_both
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
