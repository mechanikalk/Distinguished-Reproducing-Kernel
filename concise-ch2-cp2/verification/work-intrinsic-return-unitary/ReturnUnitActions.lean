import ReturnUnitDatum

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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

/-- Every symmetry of the input incidence is a symmetry of both
recovered incidences. Each one separately determines the other. -/
theorem uc_bridges (h : rf_solution Q e K L) :
    (Bridge Q Q H ↔ Bridge (Links K) (Links K) H) ∧
    (Bridge Q Q H ↔ Bridge (Links L) (Links L) H) := by
  have both {Q : X → X → Prop} (s : rf_solution Q e K L) (b : Bridge Q Q H) :
      Bridge (Links K) (Links K) H ∧ Bridge (Links L) (Links L) H := by
    obtain ⟨k,l,_⟩ := po_outputs (ev_solution_iff.mp (rf_solution_iff.mp s))
    exact ⟨po_move_bridge k (po_core_map b),po_move_bridge l (po_other_map (po_core_map b))⟩
  have back {R : X → X → Prop} (s : rf_solution R e K L) (b : Bridge R R H) :
      Bridge Q Q H := by
    obtain ⟨k,l⟩ := both s b
    rcases (po_outputs (ev_solution_iff.mp (rf_solution_iff.mp h))).2.2 with ⟨u,_⟩|⟨v,_⟩
    · exact po_move_bridge u.reverse k
    exact po_move_bridge v.reverse l
  exact ⟨⟨fun b => (both h b).1,back (rf_again h).1⟩,
    ⟨fun b => (both h b).2,back (rf_again h).2.1⟩⟩

/-- For arbitrary total, onto correspondences either complete table
has precisely the incidence symmetries that fix the reference. -/
theorem uc_exact_action (h : rf_solution Q e K L)
    (left : ∀ x, ∃ y, H x y) (right : ∀ y, ∃ x, H x y) :
    (ir_carry H K K ↔ Bridge Q Q H ∧ H e e) ∧
    (ir_carry H L L ↔ Bridge Q Q H ∧ H e e) := by
  obtain ⟨_,k,l⟩ := tn_one h h left right
  exact ⟨k.trans (and_congr (uc_bridges h).1.symm Iff.rfl),
    l.trans (and_congr (uc_bridges h).2.symm Iff.rfl)⟩

/-- A simultaneous line motion fixing the evaluation point is already
the identity on rows. Repeated labels away from the axis remain possible. -/
theorem uc_line_fixed (h : rf_solution Q e K L) (m : sc_pair Q H H) :
    H e e ↔ ∀ x y, H x y → SameRow Q x y := by
  constructor
  · intro he x y xy
    obtain ⟨o,D,M,sym,d,t⟩ := (mt_equation.mp h).1
    have g := (uc_equivalent.mpr t).1
    have a := (uc_same_actions sym d g).mp m
    exact (lm_twist_row sym d).mp (ct_faithful g.1 (ex_live_e g.1 g.2.1)
      (mt_ne g.2.1 (g.2.2.1 e (.inl rfl))) (uc_initial g)
      (sc_refl _) a rfl he (fun _ => Iff.rfl) rfl xy)
  intro fixed
  obtain ⟨a,ea⟩ := m.1.1 e
  have eq : a=e := h.1 (.inl rfl) (fun t => (fixed e a ea t).symm)
  exact eq ▸ ea

/-- Among the simultaneous line motions the full comparison tables
detect exactly whether the motion acts trivially on incidence rows. -/
theorem uc_detect (h : rf_solution Q e K L) (m : sc_pair Q H H) :
    (ir_carry H K K ↔ ∀ x y, H x y → SameRow Q x y) ∧
    (ir_carry H L L ↔ ∀ x y, H x y → SameRow Q x y) := by
  have b : Bridge Q Q H := ⟨m.1.1,m.1.2.1,fun a c => m.2.2 a c⟩
  have iff := uc_line_fixed h m
  have key : (Bridge Q Q H ∧ H e e) ↔ ∀ x y, H x y → SameRow Q x y :=
    ⟨fun k => iff.mp k.2,fun t => ⟨b,iff.mpr t⟩⟩
  obtain ⟨a,c⟩ := uc_exact_action h m.1.1 m.1.2.1
  exact ⟨a.trans key,c.trans key⟩

#print axioms uc_bridges
#print axioms uc_exact_action
#print axioms uc_line_fixed
#print axioms uc_detect
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
