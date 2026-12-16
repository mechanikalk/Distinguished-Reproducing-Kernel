import ReturnSignedFreeze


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
variable {E F O I J : Y} {U : X → Prop} {V W : X → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

/-- A bound on the unit marks makes their comparison closure a bounded
    state. Its membership is unchanged by adding the unit. -/
theorem sd_mark_freeze (s : Start Q e f o)
    (bound : lub_upper Q e f (Projective.Mark Q e) b) :
    mc_pos Q e f o (mc_hull Q e f (Projective.Mark Q e)) ∧
    ∀ x, mc_sum Q e f (mc_hull Q e f (Projective.Mark Q e)) (mc_point Q e f e) x ↔
      mc_hull Q e f (Projective.Mark Q e) x := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  have fe := adjoint_unit p
  have fixed : ∀ i, Projective.Mark Q e i → Adjoint Q e f i i :=
    fun _ mi => mark_fixed p mi
  have st := mc_close s fixed ⟨e,hr_unit s⟩ ⟨b,bound⟩
  have oe := lub_le s (lub_unit_positive s)
  refine ⟨⟨st,mc_down s st (mc_in fe (hr_unit s)) oe⟩,?_⟩
  intro x
  constructor
  · intro sum
    refine ⟨sum.1,?_⟩
    intro t top
    refine sum.2 t ⟨top.1,?_⟩
    rintro z ⟨a,c,ua,ce,ac⟩
    obtain ⟨k,ae⟩ := g.sum_exists p.origin ua.1.1 fe.1
    have zk := positive_below_add p s.from_contact (norm_refl p ua.1.1) ce ac ae
    refine norm_trans p s.from_contact zk ((mc_add_residual s fixed fe top.1).mpr ?_ a k ua ae)
    exact fun _ _ mi ie => top.2 _ (mi.step ((p.incidence.projective_plus p.moves _ _ _).mpr ie))
  intro ux
  exact mc_sum_intro s st (mc_principal s fe) ux oe (g.plus_zero ux.1.1 p.origin)

/-- A single positive translation suffices to characterize the
    absence of a common upper bound on all unit marks. -/
theorem sd_no_freeze_iff (s : Start Q e f o) :
    hr_unbounded Q e f ↔
      ∀ U, mc_state Q e f U → (∀ x, mc_sum Q e f U (mc_point Q e f e) x ↔ U x) → False := by
  constructor
  · intro nh U u still
    have fe := adjoint_unit s.1.spine
    apply sd_no_shift s nh u (lub_unit_positive s)
    intro a c ua ae
    exact (still c).mp (mc_sum_intro s u (mc_principal s fe) ua (norm_refl s.1.spine fe.1) ae)
  intro no b fb bound
  obtain ⟨a,still⟩ := sd_mark_freeze s (b:=b) ⟨fb,bound⟩
  exact no _ a.1 still

/-- Cancellation at a particular summand needs only the inverse law there. -/
theorem sd_cancel_of_inv (s : Start Q e f o) (u : mc_state Q e f U)
    (v : mc_state Q e f V) (w : mc_state Q e f W)
    (inv : ∀ z, mc_sum Q e f U (mc_neg Q e f o U) z ↔ mc_point Q e f o z)
    (eq : ∀ z, mc_sum Q e f U V z ↔ mc_sum Q e f U W z) : ∀ z, V z ↔ W z := by
  have neg := mc_neg_state s u
  have left (z : X) := (mc_sum_comm s).trans (inv z)
  intro z
  exact (pm_unshift s neg u v left z).symm.trans
    ((pm_sum_congr (fun _ => Iff.rfl) eq z).trans (pm_unshift s neg u w left z))

theorem sd_cancel (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (u : mc_state Q e f U) (v : mc_state Q e f V) (w : mc_state Q e f W)
    (eq : ∀ z, mc_sum Q e f U V z ↔ mc_sum Q e f U W z) : ∀ z, V z ↔ W z :=
  sd_cancel_of_inv s u v w (fun _ => sd_inv h s nh u) eq

/-- A frozen cut would cancel out of U + 1 = U + 0 to give 1 = 0. -/
theorem sd_cancel_iff (h : rf_law Q e o) (s : Start Q e f o) :
    hr_unbounded Q e f ↔
      ∀ U V W, mc_state Q e f U → mc_state Q e f V → mc_state Q e f W →
        (∀ z, mc_sum Q e f U V z ↔ mc_sum Q e f U W z) → ∀ z, V z ↔ W z := by
  refine ⟨fun nh _ _ _ => sd_cancel h s nh,?_⟩
  intro cancel
  apply (sd_no_freeze_iff s).mpr
  intro U u still
  have p := s.1.spine
  have fe := adjoint_unit p
  have eq := cancel _ _ _ u (mc_principal s fe) (mc_principal s (adjoint_zero p))
    (fun z => (still z).trans (mc_sum_zero s u).symm) e
  exact lub_absurd s (lub_unit_positive s) (eq.mp (norm_refl p fe.1))

theorem sd_inv_iff (h : rf_law Q e o) (s : Start Q e f o) :
    hr_unbounded Q e f ↔ ∀ U, mc_state Q e f U →
      ∀ x, mc_sum Q e f U (mc_neg Q e f o U) x ↔ mc_point Q e f o x := by
  refine ⟨fun nh _ u _ => sd_inv h s nh u,?_⟩
  intro inv
  exact (sd_cancel_iff h s).mpr (fun _ _ _ u v w => sd_cancel_of_inv s u v w (inv _ u))

/-- Uniqueness of the common point of any nested bisection chain is
    exactly the inverse law for comparison states. No assertion that
    a common point exists enters the equivalence. -/
theorem sd_single_iff (h : rf_law Q e o) (s : Start Q e f o) :
    hr_single Q e o ↔ ∀ U, mc_state Q e f U →
      ∀ x, mc_sum Q e f U (mc_neg Q e f o U) x ↔ mc_point Q e f o x :=
  (hr_single_iff h s).trans (sd_inv_iff h s)

#print axioms sd_mark_freeze
#print axioms sd_no_freeze_iff
#print axioms sd_cancel_of_inv
#print axioms sd_cancel
#print axioms sd_cancel_iff
#print axioms sd_inv_iff
#print axioms sd_single_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
