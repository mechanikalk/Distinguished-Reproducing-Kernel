import ReturnShiftOutput
import ReturnCutSelection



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


variable {L A B : X → X → X → Prop}

/-- A single compact evaluation supplies a pair without testing any
    candidate second table. -/
theorem sh_partner (r : ReturnsAt K e f o) : Partners K (sh_table K) e f o := by
  have dual := sh_exact r
  obtain ⟨p,anc,ab,k⟩ := datum_iff.mp r.datum
  exact partners_iff.mpr ⟨p,anc,ab,k,fun x y z =>
    (dual x y z).trans ((datum_links r.datum).dual e false x y z)⟩

theorem sh_choose (r : ReturnsAt K e f o) :
    Partners K L e f o ↔ Agree L (sh_table K) := by
  constructor
  · intro du x y z
    exact (sd_pair_dual du x y z).trans (sh_exact r x y z).symm
  intro eq
  obtain ⟨p,anc,ab,k,l⟩ := partners_iff.mp (sh_partner r)
  exact partners_iff.mpr ⟨p,anc,ab,k,fun x y z => (eq x y z).trans (l x y z)⟩

/-- Both product identities and the inverse at a regular value are
    consequences of the row rule. No second table is supplied. -/
theorem sh_derive (r : ReturnsAt K e f o) :
    kc_trial K (sh_table K) e f o ∧ kc_product K (sh_table K) e o ∧
      ∀ x y z, sh_table K x y z ↔ ∃ a d,
        IntrinsicSum (Links K) x a o ∧ K a y d ∧
        ((Origin (Links K) d ∧ Origin (Links K) z) ∨ Projective.inverse (Links K) e d z) :=
  ⟨kc_trial_iff.mpr (sh_partner r),(kc_product_iff r).mpr (sh_partner r),
    (kc_reciprocal r).mp (sh_partner r)⟩

/-- Any regular row translation recovers the old value on reversal.
    Existence of the translation already excludes the exceptional cell. -/
theorem sh_cell (du : Partners K L e f o) (g : RowChart (Links K) e f o x y a) :
    K x y t ↔ L a y t := by
  have r := datum_returns_at du.1
  obtain ⟨p,anc,ab,_⟩ := geometry r
  have send {z} (h : K x y z) := (sh_pre r a y z).mp (.inr ⟨x,g,h⟩)
  apply Iff.trans _ (sd_pair_dual du a y t).symm
  refine ⟨send,?_⟩
  intro cell
  obtain ⟨v,old⟩ := Escape.table_value r x y
  obtain ⟨_,_,_,only⟩ := dual_value p anc ab false a y
  exact ((only v (send old)).trans (only t cell).symm) ▸ old

#print axioms sh_partner
#print axioms sh_choose
#print axioms sh_derive
#print axioms sh_cell
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
