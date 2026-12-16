import CoordLiteral
import CoordCompare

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

/-- For a given presentation of a recovered solution, the arithmetic
    comparisons in this statement are quantified tests. -/
def cq_findings (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) :=
  (∀ d, ro_positive Q e o d →
    let S := cq_cut Q e o d
    cq_regular Q e o S ∧
      (∀ s, cq_lub Q e o S s ↔ ro_positive Q e o s ∧ cq_cube Q e o s d) ∧
      ((∃ x, K x e d) ↔ ∃ s, cq_lub Q e o S s) ∧
      ((∃ x, L x e d) ↔ ∃ s, cq_lub Q e o S s)) ∧
  (cq_complete Q e o → ∀ Z : Prop, ¬ Z ∨ ¬ ¬ Z) ∧
  ∀ (Y : Type) (O E : Y) (plus minus times : Y → Y → Y) (F : X → Y → Prop),
    pz_real Q e o O E plus minus times F →
      (cq_complete Q e o ↔ cq_whole (cq_inc O plus times))

theorem cq_readings (w : rw_marked Q e o f M D P) (r : Concise.ContactInput.readings Q e K L) :
    cq_findings Q e o K L :=
  ⟨fun _ => cq_column w r,cq_binary w,fun _ _ _ _ _ _ _ => cq_transfer w⟩

/-- The same solution carries the new contact sentence, its return, the
    order test on both presentations, and the rule for reading a record. -/
theorem cq_return (h : edgeReturn Q) :
    let N := tl_missing (translateAll Q)
    ∃ e o i n K L, rax_solution Q e K L ∧ Concise.ContactInput.readings Q e K L ∧
      Concise.ContactInput.readings N e K L ∧
      IntrinsicSum Q e n o ∧ am_mul Q e o i i n ∧
      ∀ T, pure_chain K L
        (edgeReturn Q ∧ (edgeReturn Q ↔ rows Q) ∧ Equivalent Q N ∧ edgeReturn N ∧
          tn_components Q e o ∧ pz_description Q e o i K L ∧
          cq_findings Q e o K L ∧ cq_findings N e o K L ∧
          (∀ Z W, pure_chain K L Z W → (W ↔ Z))) T → T := by
  obtain ⟨e,o,f,M,D,i,n,w,en,ii,_⟩ := ixc_operators (ce_previous.mp h)
  obtain ⟨d,again,_⟩ := tl_repeat (ce_rows.mp h)
  have r := tl_pair w
  have b := tl_again w d r
  have s := au_build w
  exact ⟨e,o,i,n,_,_,rax_solution_iff.mpr s,r,b,en,ii,
    au_register _ ⟨h,ce_rows,d,ce_rows.mpr again,tn_build w,pz_build w en ii r,
      cq_readings w r,cq_readings (au_marked d w) b,fun _ _ => au_chain_iff s⟩ X Q e _ _ s⟩

/-- A missing doubled unit rules out every arithmetical comparison
    with a reference satisfying the indicated supremum property. -/
theorem cq_exclude (w : rw_marked Q e o f M D P) (miss : ¬ tx_root Q e o) :
    ¬ cq_decided Q e o ∧ ¬ cq_complete Q e o ∧
      ∀ (Y : Type) (O E : Y) (plus minus times : Y → Y → Y),
        cq_whole (cq_inc O plus times) → ¬ ∃ F, pz_real Q e o O E plus minus times F := by
  obtain ⟨d,ee⟩ := (an_group w).reversible.total e e
  have pe := ro_unit w
  have bad : ¬ cq_decided Q e o :=
    fun h => miss ((cq_double w ee).mpr (h _ (cq_regular_cut w (ro_rise w pe.1 pe ee))))
  have gap : ¬ cq_complete Q e o := fun h => bad (cq_restrict h)
  exact ⟨bad,gap,fun _ _ _ _ _ _ c ⟨_,r⟩ => gap ((cq_transfer w r).mpr c)⟩

#print axioms cq_findings
#print axioms cq_readings
#print axioms cq_return
#print axioms cq_exclude
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
