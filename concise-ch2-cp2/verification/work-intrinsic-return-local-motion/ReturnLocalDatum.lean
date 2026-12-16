import ReturnLocalSign
import ReturnLocalCarryOrigin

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


variable {L : X → X → X → Prop}
variable {s n g : X}


variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}
variable {V W Z P H J A₁ B₁ A₂ B₂ : X → Prop}
variable {α β γ δ ε ζ : (X → Prop) × (X → Prop)}

/-- Local tests on the incidence after one column motion. There is
    no external space, sign, addition law or supplied involution. -/
def lm_test (Q : X → X → Prop) (e o : X) (D : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ sc_pair Q D D ∧
  lm_anchored (ProbeHit Q D) e o ∧ lm_support (ProbeHit Q D) e ∧
  lm_bound (ProbeHit Q D) e ∧ lm_mobile (ProbeHit Q D) e

def lm_datum (Q : X → X → Prop) := ∃ e o D, lm_test Q e o D

theorem lm_read :
    lm_test Q e o D ↔ (∀ x y, Q x y → Q y x) ∧ sc_pair Q D D ∧ lm_law (ProbeHit Q D) e o :=
  and_congr Iff.rfl (and_congr Iff.rfl (and_congr lm_anchor_iff Iff.rfl))

theorem lm_alternative (v : lm_test Q e o D) :
    Equivalent Q (ProbeHit Q D) ∨ Equivalent Q (po_other (ProbeHit Q D)) := by
  obtain ⟨sy,d,h⟩ := lm_read.mp v
  obtain ⟨_,g⟩ := lm_growth.mp h
  rcases lm_sign sy d h with pos|neg
  · left
    intro x y
    obtain ⟨u,yu⟩ := d.1.1 y
    exact (Iff.intro (sy x y) (sy y x)).trans
      (((pos yu x).trans ⟨sy _ _,sy _ _⟩).trans (rb_hit sy d yu x).symm)
  right
  intro x y
  obtain ⟨u,yu⟩ := d.1.1 y
  exact (lm_undo sy d h.1.1 yu x).symm.trans
    (((po_read g.1 (po_opposite g.1) (neg yu)).symm).trans (po_at g.1 x y).symm)

/-- The full projective criterion, including the choice of
    presentation, follows from the local motion test and conversely. -/
theorem lm_polar : lm_datum Q ↔ po_datum Q := by
  constructor
  · rintro ⟨e,o,D,v⟩
    obtain ⟨M,h⟩ := lm_growth.mp (lm_read.mp v).2.2
    rcases lm_alternative v with c|c
    · exact ⟨e,o,M,po_move h.1 c.reverse⟩
    obtain ⟨a,b,N,g⟩ := po_closed ⟨_,_,_,h.1⟩
    exact ⟨a,b,N,po_move g c.reverse⟩
  rintro ⟨e,o,M,g⟩
  rcases po_choose g with ⟨a,N,_,r,_⟩|⟨a,N,_,r,_⟩
  · exact ⟨a,o,Eq,lm_read.mpr ⟨g.1,sc_refl Q,lm_growth.mpr
      ⟨N,po_move_return r (fun x y => (identity_probe x y).symm)⟩⟩⟩
  exact ⟨a,o,po_neg Q o,lm_read.mpr ⟨g.1,(po_opposite g).1,lm_growth.mpr ⟨N,r⟩⟩⟩

theorem lm_exact : lm_datum Q ↔ pj_datum Q :=
  lm_polar.trans (po_equivalence.trans pj_exist.symm)

theorem lm_core (v : lm_test Q e o D) : Equivalent (po_core Q) (ProbeHit Q D) := by
  have u := lm_compact.mp ⟨e,o,(lm_read.mp v).2.2⟩
  rcases lm_alternative v with c|c
  · exact fun x y => (po_core_eq c x y).trans (po_clean u x y)
  exact fun x y => (po_core_eq c x y).trans ((po_unordered u.1 x y).trans (po_clean u x y))

/-- The motion has unique outputs up to rows even when the marks
    and the displacement used to witness the tests are different. -/
theorem lm_unique (p : lm_test Q e o D) (q : lm_test Q a b M)
    (xu : D x u) (xv : M x v) : SameRow Q u v := by
  intro z
  exact (Iff.intro (p.1 u z) (p.1 z u)).trans
    ((rb_hit p.1 p.2.1 xu z).symm.trans
      ((lm_core p z x).symm.trans ((lm_core q z x).trans
        ((rb_hit q.1 q.2.1 xv z).trans ⟨p.1 _ _,p.1 _ _⟩))))

#print axioms lm_test
#print axioms lm_datum
#print axioms lm_read
#print axioms lm_alternative
#print axioms lm_polar
#print axioms lm_exact
#print axioms lm_core
#print axioms lm_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
