import SignedSurface
import SignedJoint
import SignedFieldSign
import SignedReversibleZero
import SignedFixedFace
import SignedOpposites
import SignedComparison
import SignedDeterminant
import SignedRiesz
import CoordLiteral
import ReturnArithmeticModels
import SignedHeatFailures
set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}

open Concise.ContactInput (edgeReturn)
open NativeIncidencePlane (Origin)

/-- Geometric claims to be recorded, with the row operations in their
    conclusions. The original universal simplifier rules are not inputs. -/
def hs_geometry (Q : X → X → Prop) (e o f : X) (K L : X → X → X → Prop) :=
  edgeReturn Q ∧ rax_solution Q e K L ∧
  (∃ a R N, hs_frame_input Q e o a R N) ∧
  hs_cells Q e o true K ∧ hs_cells Q e o false L ∧
  hs_orientation_test Q e o K L ∧
  (∀ sign, hs_reversal Q e o sign (hs_mirror Q e o f)) ∧
  (∀ A : X × X, Aligned Q e A.1 → ∃ U, hs_mirror Q e o f A U) ∧
  (∀ x, ∃ u, hs_mirror Q e o f (e,x) (e,u)) ∧
  (∀ x u, hs_mirror Q e o f (e,x) (e,u) → (rball Q e o x ↔ rball Q e o u)) ∧
  (∀ x y u v, hs_mirror Q e o f (e,x) (e,u) → hs_mirror Q e o f (e,y) (e,v) →
    (∀ sign q t, hs_read Q e o sign e x e y q t ↔ hs_read Q e o sign e u e v q t) ∧
    (∀ z, K x y z ↔ K v u z) ∧ (∀ z, L x y z ↔ L v u z)) ∧
  (∃ x y z i k, rball Q e o x ∧ rball Q e o y ∧ rball Q e o z ∧
    hs_mirror Q e o f (e,x) (e,x) ∧ hs_mirror Q e o f (e,y) (e,z) ∧
    K x y i ∧ ¬ K x z i ∧ L x y k ∧ ¬ L x z k) ∧
  (∀ sign, ¬ ∃ rule : (Fin 3 → X) → (Fin 3 → Fin 3 → X) → (Fin 3 → X) → (Fin 3 → Fin 3 → X) → X,
    ∀ x y, rball Q e o x → rball Q e o y → ∀ a b c d,
      hs_packet Q e o true (hs_triad e o x y) a b →
      hs_packet Q e o false (hs_triad e o x y) c d →
      hs_omega Q e o sign (e,o) (e,x) (e,y) (rule a b c d)) ∧
  (∀ j i, (ConstantRow K j i ↔ SameRow Q j o ∧ SameRow Q e i) ∧
    (ConstantRow L j i ↔ SameRow Q j o ∧ SameRow Q e i)) ∧
  (rax_solution (Links K) e K L ∧ rax_solution (Links L) e K L) ∧
  (∀ R i, rax_solution R i K L ↔ hs_unit K i ∧ (Equivalent R (Links K) ∨ Equivalent R (Links L))) ∧
  (hs_face K ∧ hs_face L) ∧
  ((∀ x y z, hs_resolve K x y z ↔ K x y z) ∧
    (∀ x y z, hs_resolve L x y z ↔ L x y z)) ∧
  (∀ Z T, rpb_test Q o Z → hs_either Q e o Z T → Equivalent Q (Links T) →
    ∀ x t, rball Q e o x → ¬ SameRow Q x o → T x x t →
      (hs_channel Q e o Z T ↔ ¬ rball Q e o t) ∧
      (rax_admits Q e Z ↔ ¬ rball Q e o t) ∧
      (¬ rax_admits Q e Z ↔ rball Q e o t)) ∧
  (∀ (T : X → X → X → Prop), ∀ i j b N H J Z, rw_marked (Links T) i j b N H J →
    rpb_test (Links T) j Z → hs_either (Links T) i j Z T →
    Equivalent (Links T) (Links (hs_resolve T)) ∧ hs_face (hs_resolve T) ∧
    (∀ x y z, hs_resolve (hs_resolve T) x y z ↔ hs_resolve T x y z) ∧
    (hs_face T ↔ ∀ x y z, hs_resolve T x y z ↔ T x y z) ∧
    (hs_face T ↔ rax_admits (Links T) i Z) ∧
    ∀ U, hs_face U → hs_unit U i → Equivalent (Links T) (Links U) →
      (∀ x y z, hs_resolve T x y z ↔ U x y z) ∧
      (∀ x y z, hs_mate (hs_resolve T) x y z ↔ hs_mate U x y z)) ∧
  (∃ j b N H J Z, rw_marked (Links K) e j b N H J ∧
    rpb_test (Links K) j Z ∧ hs_channel (Links K) e j Z K ∧
    hs_feedback_channel (Links K) e j Z K ∧ raq_move (Links K) e j Z ∧
    hs_signal_rules (Links K) e j Z) ∧
  (∃ j b N H J Z, rw_marked (Links L) e j b N H J ∧
    rpb_test (Links L) j Z ∧ hs_channel (Links L) e j Z L ∧
    hs_feedback_channel (Links L) e j Z L ∧ raq_move (Links L) e j Z ∧
    hs_signal_rules (Links L) e j Z) ∧
  (∀ Z T, rpb_test Q o Z → hs_channel Q e o Z T →
    (Equivalent Q (Links T) ↔ rax_admits Q e Z) ∧
    (Equivalent Q (Links T) ↔ (∃ x y, Q x y ∧ Links T x y) ∧ (∃ a b, ¬ Links T a b)) ∧
    (Equivalent Q (Links T) ↔ ∀ n z, rf_cycle Q Z e n → Z n e e z → Origin Q z) ∧
    (((∀ x y, Q x y → Links T x y) ∧ (∃ x y, Links T x y ∧ ¬ Q x y)) ↔ (∀ x y, Links T x y)) ∧
    (Equivalent Q (Links T) → (¬ Q e e ∧ Concise.ContactInput.observe Q e T (hs_mate T)) ∨
      (Q e e ∧ Concise.ContactInput.observe Q e (hs_mate T) T))) ∧
  (∃ Z T, rpb_test Q o Z ∧ hs_channel Q e o Z T ∧
    (∀ x y, Links T x y) ∧ ¬ rax_admits Q e Z) ∧
  (∃ Z T, rpb_test Q o Z ∧ Equivalent Q (Links T) ∧ ¬ rax_admits Q e Z ∧
    ((Q e e ∧ (∀ x y z, T x y z ↔ rf_value Q Z e x y z)) ∨
     (¬ Q e e ∧ (∀ x y z, T x y z ↔ rf_partner Q Z e x y z)))) ∧
  (¬ Links K e e ∧ Links L e e) ∧
  ((∀ x y z, hs_mate K x y z ↔ L x y z) ∧ (∀ x y z, hs_mate L x y z ↔ K x y z)) ∧
  ((∀ x y z, hs_mate (hs_mate K) x y z ↔ K x y z) ∧
    (∀ x y z, hs_mate (hs_mate L) x y z ↔ L x y z)) ∧
  (∀ R i U V, rax_solution R i U V →
    ((∀ x y z, K x y z ↔ U x y z) ↔ (∀ x y z, L x y z ↔ V x y z))) ∧
  (∀ i, hs_unit K i ↔ SameRow Q e i) ∧
  (∀ x y z, (IntrinsicSum Q x y z ↔ IntrinsicSum (Links K) x y z) ∧
    (IntrinsicSum Q x y z ↔ IntrinsicSum (Links L) x y z)) ∧
  (∀ i, hs_unit K i →
    (∀ x y a, (ap_value Q e o x y a ↔ hs_decode (Links K) i K L x y a) ∧
      (ap_value Q e o x y a ↔ hs_decode (Links L) i K L x y a)) ∧
    (∀ a b, am_star Q e o a b ↔ hs_decode (Links K) i K L a i a ∧ hs_decode (Links K) i K L i a b) ∧
    (∀ a x y, am_mul Q e o a x y ↔ hs_decode (Links K) i K L a i a ∧
      ∀ t, ∃ b d c, hs_decode (Links K) i K L x t b ∧ hs_decode (Links K) i K L i b d ∧
        hs_decode (Links K) i K L a d c ∧ hs_decode (Links K) i K L y t c)) ∧
  (∀ R e' o' f' M' D' P', rw_marked R e' o' f' M' D' P' →
    (∀ x y z, K x y z ↔ ac_compact R e' o' x y z) →
    (∀ x y z, L x y z ↔ ac_partner R e' o' x y z) →
    SameRow Q e e' ∧ SameRow Q o o' ∧
    (∀ x y z, IntrinsicSum Q x y z ↔ IntrinsicSum R x y z) ∧
    (∀ a b, am_star Q e o a b ↔ am_star R e' o' a b) ∧
    (∀ a x y, am_mul Q e o a x y ↔ am_mul R e' o' a x y) ∧
    (∀ x y a, ap_value Q e o x y a ↔ ap_value R e' o' x y a) ∧
    (∀ x y, SameRow Q x y ↔ SameRow R x y) ∧
    (∀ a b, ac_recip Q e o a b ↔ ac_recip R e' o' a b) ∧
    (∀ sign a x b y r, hs_pair Q e o sign a x b y r ↔ hs_pair R e' o' sign a x b y r) ∧
    (∀ sign a x b y q t, hs_read Q e o sign a x b y q t ↔ hs_read R e' o' sign a x b y q t)) ∧
  ((∀ x y z, hs_rebuild K x y z ↔ K x y z) ∧
    (∀ x y z, hs_rebuild L x y z ↔ L x y z)) ∧
  (∀ U, Equivalent (Links U) (Links K) → (∀ i, hs_unit U i ↔ hs_unit K i) →
    ∀ x y z, hs_rebuild U x y z ↔ K x y z) ∧
  (∀ U, Equivalent (Links U) (Links L) → (∀ i, hs_unit U i ↔ hs_unit L i) →
    ∀ x y z, hs_rebuild U x y z ↔ L x y z) ∧
  (∀ T, hs_transport Q T ↔ hs_reversible Q T ∧
    ∀ x y, (Origin Q y ∨ sx_quiet Q y x) → (T x y ↔ T o o)) ∧
  (hs_reversible Q (fun x _ => Origin Q x) ∧ ¬ hs_transport Q (fun x _ => Origin Q x)) ∧
  (∀ x y a, hs_label Q e x y a ↔ Aligned Q e a ∧
    ((Origin Q y ∨ sx_quiet Q y x) ∧ Origin Q a ∨
      (¬ Origin Q a ∧ ∀ T, hs_reversible Q T → (T x y ↔ T a e)))) ∧
  ((∀ T, (hs_transport Q T ↔ hs_transport (Links K) T) ∧
      (hs_transport Q T ↔ hs_transport (Links L) T)) ∧
    ∀ x y a, (ap_value Q e o x y a ↔ hs_label (Links K) e x y a) ∧
      (ap_value Q e o x y a ↔ hs_label (Links L) e x y a)) ∧
  ((∀ a b, am_star Q e o a b ↔ hs_label Q e a e a ∧ hs_label Q e e a b) ∧
    (∀ a x y, am_mul Q e o a x y ↔ hs_label Q e a e a ∧
      ∀ t, ∃ b d c, hs_label Q e x t b ∧ hs_label Q e e b d ∧
        hs_label Q e a d c ∧ hs_label Q e y t c)) ∧
  (∀ z, hs_transport Q (fun x y => K x y z) ∧ hs_transport Q (fun x y => L x y z)) ∧
  rax_admits Q e (hs_label_move Q e) ∧
  (∀ T, hs_transport Q T ↔ ∀ i j v k u t, hs_label_move Q e i j v u →
    hs_label_move Q e j i k t → (T u k ↔ T v t)) ∧
  (∀ x y v u, (hs_label_move Q e x y v u ↔ hs_label_move (Links K) e x y v u) ∧
    (hs_label_move Q e x y v u ↔ hs_label_move (Links L) e x y v u)) ∧
  ((∀ x y z, K x y z ↔ rf_value Q (hs_label_move Q e) e x y z) ∧
    (∀ x y z, L x y z ↔ rf_partner Q (hs_label_move Q e) e x y z)) ∧
  (∀ sign x y v, ∃ u, hs_chart_action Q e o sign x y v u) ∧
  (∀ sign x y v u, hs_pair Q e o sign e x e y o →
    (hs_chart_action Q e o sign x y v u ↔ SameRow Q u o)) ∧
  (∀ sign s v y c u, hs_pair Q e o sign s v e y o → Aligned Q e c →
    ∃ a x b z, Aligned Q e a ∧ IntrinsicSum Q a b c ∧ IntrinsicSum Q x z u ∧
      hs_increment Q e o sign y s v c u b z ∧ hs_increment Q e o sign y s v a x b z) ∧
  ((∀ x y z, K x y z ↔ rf_reproduce Q (hs_chart_action Q e o true x y) e z) ∧
    (∀ x y z, L x y z ↔ rf_inverse Q (hs_chart_action Q e o false x y) e z)) ∧
  (∀ n u v a b, IntrinsicSum Q e n o →
    rf_reproduce Q (hs_chart_action Q e o true e e) e u →
    rf_inverse Q (hs_chart_action Q e o false n e) e v →
    (rgc_eval Q e o a e e u ↔ rd_terminal Q e o a) ∧
    (rgc_partner Q e o b n e v ↔ rd_terminal Q e o b)) ∧
  (∃ R, hs_sections Q R ∧ ∃ i j, R i j) ∧
  (∀ x y u v, ev_link Q x y u v ↔ ∀ R, hs_sections Q R → (R x y ↔ R u v)) ∧
  (∀ R, hs_sections Q R → (∃ i j, R i j) →
    ∀ sign x y a b, hs_section_read R (hs_chart_action Q e o sign x y) a b ↔
      rf_reproduce Q (hs_chart_action Q e o sign x y) a b) ∧
  (∃ R, hs_perp_motion Q R) ∧
  (∀ R, hs_perp_motion Q R → ∀ x u v, R x u → R u v → IntrinsicSum Q x v o) ∧
  (∀ R, hs_perp_motion Q R → ∀ x y u v a b, R x u → R y v →
    am_star Q e o a b → am_mul Q e o a x y → am_mul Q e o b u v) ∧
  (∀ R, hs_perp_motion Q R → ∀ x y u v, R x u → R y v →
    ∀ a, ap_value Q e o x y a ↔ ap_value Q e o v u a) ∧
  (∀ R, hs_perp_motion Q R → ∀ x y u v, R x u → R y v →
    ∀ z, (K x y z ↔ K v u z) ∧ (L x y z ↔ L v u z)) ∧
  (∀ R, hs_perp_motion Q R →
    (∀ x y z, K x y z ↔ hs_motion_read Q R (hs_chart_action Q e o true x y) e z) ∧
    (∀ x y z, L x y z ↔
      (Origin Q z ∧ hs_motion_read Q R (hs_chart_action Q e o false x y) e z) ∨
        hs_motion_read Q R (hs_chart_action Q e o false x y) z e)) ∧
  (∀ R, (hs_perp_motion Q R ↔ hs_reversing_turn K R) ∧
    (hs_perp_motion Q R ↔ hs_reversing_turn L R)) ∧
  (∀ S R, TableSelected K S → hs_reversing_turn K R →
    ∀ x y u v z, S x y → R y v → R x u → S u z → hs_half K z v) ∧
  (∀ R, hs_perp_motion Q R → ∀ x y u v a b, R x u → R y v →
    ap_value Q e o x v a → ap_value Q e o y u b → IntrinsicSum Q a b o) ∧
  hs_column_rule Q e o K ∧
  (∀ V, hs_column_rule Q e o V ↔ ∀ x y z, V x y z ↔ K x y z) ∧
  (∀ x y z, K x y z ↔ hs_from_lengths Q e o x y z) ∧
  (∃ i j, ¬ SameRow Q i j ∧ IntrinsicSum Q i j o ∧ am_star Q e o i j ∧
      (∀ x y z, hs_diagonal_read Q e o i j x y z ↔ K x y z) ∧
      (∀ x y, ∃ t s n, hs_diagonal_data Q e o i x y t s n) ∧
      (∀ x y t s n, hs_diagonal_data Q e o i x y t s n →
        am_star Q e o t t ∧ am_star Q e o s s ∧ am_star Q e o n n ∧
        (∀ I d u v, hs_trace_run Q e o t n I d u v → am_star Q e o u u ∧ am_star Q e o v v) ∧
        (∀ I d u v, hs_trace_run Q e o s n I d u v → am_star Q e o u u ∧ am_star Q e o v v) ∧
        (∀ a b c u v, hs_pair Q e o true e x e x a → hs_pair Q e o true e y e y b →
          am_mul Q e o a b c →
          (hs_read Q e o true e x e y u v ↔ hs_div Q e o n c v ∧ IntrinsicSum Q u v e)))) ∧
  (∃ i j, ¬ SameRow Q i j ∧ am_star Q e o i j ∧ IntrinsicSum Q i j o ∧ am_mul Q e o i j e ∧
    ∀ V, hs_pattern Q K V →
      ((∀ x y z, K x y z ↔ V x y z) ↔ hs_turn_column Q e o i j V ∧ hs_trace_column Q e o V)) ∧
  (∀ U, hs_same_tests K U → hs_pattern Q K U →
    (hs_face U ↔ ∀ a z, Aligned Q e a → (K a e z ↔ U a e z))) ∧
  (∃ U i j, ¬ SameRow Q i j ∧ IntrinsicSum Q i j o ∧
      am_star Q e o i j ∧ am_mul Q e o i j e ∧
      hs_reproduction_gap K U ∧ hs_reproduction_gap L (hs_dual U) ∧
      hs_pattern Q K U ∧ hs_pattern Q L (hs_dual U) ∧
      (∀ x y z, hs_dual (hs_dual U) x y z ↔ U x y z) ∧
      hs_turn_column Q e o i j K ∧ ¬ hs_turn_column Q e o i j U ∧
      (∀ V, hs_same_tests K V → hs_pattern Q K V →
        (∀ x z, V x e z → K x e z ∨ K e x z) →
        (hs_face V ↔ hs_turn_column Q e o i j V)) ∧
      (∀ x y z, U x y z ↔ hs_reorder (fun t => SameRow Q t i ∨ SameRow Q t j) K x y z) ∧
      (∀ x y z, hs_dual U x y z ↔ hs_reorder (fun t => SameRow Q t i ∨ SameRow Q t j) L x y z) ∧
      (∀ x y z, am_star Q e o z z →
        (U x y z ↔ K x y z) ∧ (hs_dual U x y z ↔ L x y z)) ∧
      (∃ x y, Aligned Q e x ∧ IntrinsicSum Q x y o ∧ K x e j ∧ L y e i ∧
        ¬ U x e j ∧ ¬ hs_dual U y e i) ∧
      (∃ a r, Aligned Q e a ∧ K a e r ∧ U a e r ∧ ¬ K e a r)) ∧
  (hs_point_group K ∧ hs_point_group L) ∧
  (∀ R, (hs_isometry K R ↔ hs_isometry L R) ∧ (TableAction K R ↔ TableAction L R)) ∧
  (∀ R, (hs_central K R ↔ hs_central L R) ∧ (TableSelected K R ↔ TableSelected L R)) ∧
  (∀ R, hs_central K R ↔ ∃ k m, am_star Q e o k m ∧ am_mul Q e o k m e ∧
    ∀ x y, R x y ↔ am_mul Q e o k x y) ∧
  (∃ i j, ¬ SameRow Q i j ∧ IntrinsicSum Q i j o ∧ am_star Q e o i j ∧
    am_mul Q e o i j e ∧ ∀ R, TableSelected K R ↔
      (∀ x y, R x y ↔ am_mul Q e o i x y) ∨ (∀ x y, R x y ↔ am_mul Q e o j x y)) ∧
  (∀ R, TableSelected K R → ∀ x y, Chain R R x y ↔ IntrinsicSum Q x y o) ∧
  (∀ x y, (hs_half K x y ↔ IntrinsicSum Q x y o) ∧ (hs_half K x y ↔ hs_half L x y)) ∧
  (∀ x, hs_half K x x ↔ SameRow Q x o) ∧
  (∀ x y, (∀ T, TableAction K T → T x x → T y y) ↔ ∃ a, am_mul Q e o a x y) ∧
  (∀ x y, (∃ T v, TableAction K T ∧ T x x ∧ T y v ∧ hs_half K y v) ↔ ap_value Q e o x y o) ∧
  (∀ H J, (hs_guided K H J ↔ pmv_pair Q H J) ∧ (hs_guided L H J ↔ pmv_pair Q H J)) ∧
  ((∀ a x y, am_mul Q e o a x y ↔
      (hs_half K a a ∧ hs_half K y y) ∨ ∃ H J, hs_guided K H J ∧ H e a ∧ H x y) ∧
    (∀ a b, am_star Q e o a b ↔
      (hs_half K a a ∧ hs_half K b b) ∨ ∃ H J, hs_guided K H J ∧ H e a ∧ J b e) ∧
    (∀ a b, ac_recip Q e o a b ↔
      (hs_half K a a ∧ hs_half K b b) ∨ ∃ H J, hs_guided K H J ∧ H e a ∧ H b e)) ∧
  ((∀ a x y, am_mul Q e o a x y ↔
      (hs_half L a a ∧ hs_half L y y) ∨ ∃ H J, hs_guided L H J ∧ H e a ∧ H x y) ∧
    (∀ a b, am_star Q e o a b ↔
      (hs_half L a a ∧ hs_half L b b) ∨ ∃ H J, hs_guided L H J ∧ H e a ∧ J b e) ∧
    (∀ a b, ac_recip Q e o a b ↔
      (hs_half L a a ∧ hs_half L b b) ∨ ∃ H J, hs_guided L H J ∧ H e a ∧ H b e)) ∧
  ((∀ x y z, hs_dual K x y z ↔ L x y z) ∧ (∀ x y z, hs_dual L x y z ↔ K x y z)) ∧
  (hs_face (hs_dual K) ∧ (∀ x y z, hs_dual K x y z ↔ hs_mate K x y z) ∧
    (∀ x y z, hs_dual (hs_dual K) x y z ↔ K x y z)) ∧
  (hs_face (hs_dual L) ∧ (∀ x y z, hs_dual L x y z ↔ hs_mate L x y z) ∧
    (∀ x y z, hs_dual (hs_dual L) x y z ↔ L x y z)) ∧
  (∀ R : X → X → Prop, (∀ x, ∃ u, R x u) →
    (((∀ {x y u v}, R x u → R y v → ∃ z, K x y z ∧ K u v z) ∨
      (∀ {x y u v}, R x u → R y v → ∃ z, L x y z ∧ L u v z)) ↔
      (∀ {x y u v}, R x u → R y v → hs_match K L x y u v)) ∧
    (((∀ {x y u v}, R x u → R y v → ∃ z, K x y z ∧ K v u z) ∨
      (∀ {x y u v}, R x u → R y v → ∃ z, L x y z ∧ L v u z)) ↔
      (∀ {x y u v}, R x u → R y v → hs_match K L x y v u))) ∧
  (∀ R : X → X → Prop, (∀ x, ∃ u, R x u) →
    (hs_defined Q e (hs_extend Q e (SameRow Q) R) ∧
      hs_defined Q e (hs_extend Q e (am_star Q e o) R)) ∧
    ((∀ {x y u v}, R x u → R y v → hs_match K L x y u v) ↔
      ∀ sign, hs_preserves Q e o sign (hs_extend Q e (SameRow Q) R)) ∧
    ((∀ {x y u v}, R x u → R y v → hs_match K L x y v u) ↔
      ∀ sign, hs_reversal Q e o sign (hs_extend Q e (am_star Q e o) R)) ∧
    ((∀ {x y u v}, R x u → R y v → hs_match K L x y u v) →
      hs_rigid Q e o (hs_extend Q e (SameRow Q) R) (SameRow Q)) ∧
    ((∀ {x y u v}, R x u → R y v → hs_match K L x y v u) →
      hs_rigid Q e o (hs_extend Q e (am_star Q e o) R) (am_star Q e o))) ∧
  (∀ R J : X → X → Prop, (∀ x, ∃ u, R x u) → J o o → hs_rigid Q e o (hs_extend Q e J R) J →
    (∀ u, ∃ x v, R x v ∧ SameRow Q v u) ∧
    (∀ x y u v, R x u → R y v → (SameRow Q x y ↔ SameRow Q u v)) ∧
    (∀ x y z u v p, R x u → R y v → R z p → (IntrinsicSum Q x y z ↔ IntrinsicSum Q u v p)) ∧
    (∀ a b x y u v, Aligned Q e a → J a b → R x u → R y v →
      (am_mul Q e o a x y ↔ am_mul Q e o b u v))) ∧
  hs_onto Q e (hs_mirror Q e o f) ∧
  (∀ sign R, hs_reversal Q e o sign R → hs_defined Q e R → hs_rigid Q e o R (am_star Q e o)) ∧
  (∀ sign R, hs_preserves Q e o sign R → hs_defined Q e R → hs_rigid Q e o R (SameRow Q)) ∧
  (∀ sign, hs_form Q e o sign (e,o) (e,o) e) ∧
  (∀ T r, hs_form Q e o true T T r → (hs_form Q e o false T T r ↔ SameRow Q T.2 o)) ∧
  (∀ T A B i j r p d s, hs_form Q e o true T T e → hs_form Q e o false T T e →
    hs_form Q e o true A T i → hs_form Q e o true T B j → hs_form Q e o true A B r →
    am_mul Q e o i j p → IntrinsicSum Q p p d →
    (hs_form Q e o false A B s ↔ IntrinsicSum Q r s d)) ∧
  (∀ R T, hs_preserves Q e o true R → R (e,o) T →
    (hs_preserves Q e o false R ↔ SameRow Q T.2 o)) ∧
  (∀ R T, hs_reversal Q e o true R → R (e,o) T →
    (hs_reversal Q e o false R ↔ SameRow Q T.2 o)) ∧
  (∀ sign other R, hs_defined Q e R → hs_reversal Q e o sign R → ¬ hs_preserves Q e o other R) ∧
  (∀ sign R, hs_reversal Q e o sign R →
    (∀ A B C U V W, R A U → R B V → R C W →
      hs_conjugates Q e o (hs_omega Q e o sign A B C) (hs_omega Q e o sign U V W)) ∧
    (∀ A B C E U V W Z, R A U → R B V → R C W → R E Z →
      hs_conjugates Q e o (hs_cross Q e o sign A B C E) (hs_cross Q e o sign U V W Z)) ∧
    (∀ (n : Nat) (Y Z : Fin n → X × X), (∀ i, R (Y i) (Z i)) → ∀ diag prod,
      hs_packet Q e o sign Y diag prod ↔ hs_packet Q e o sign Z diag prod)) ∧
  (∀ sign A B C U V W a b c r,
    ¬ SameRow Q a o → ¬ SameRow Q b o → ¬ SameRow Q c o →
    hs_smul Q e o a A U → hs_smul Q e o b B V → hs_smul Q e o c C W →
    hs_omega Q e o sign A B C r → hs_omega Q e o sign U V W r) ∧
  (∀ sign A B C E U V W Z a b c d r,
    ¬ SameRow Q a o → ¬ SameRow Q b o → ¬ SameRow Q c o → ¬ SameRow Q d o →
    hs_smul Q e o a A U → hs_smul Q e o b B V → hs_smul Q e o c C W → hs_smul Q e o d E Z →
    hs_cross Q e o sign A B C E r → hs_cross Q e o sign U V W Z r) ∧
  (∀ a b t, hs_div Q e o a b t →
    (SameRow Q t o ↔ SameRow Q a o ∨ SameRow Q b o)) ∧
  (∀ a x, hs_pair Q e o true a x a x o ↔ SameRow Q a o ∧ SameRow Q x o) ∧
  (∀ x r, hs_pair Q e o false e x e x r → (rball Q e o x ↔ ro_positive Q e o r)) ∧
  (∀ x y, ∃ q t, hs_read Q e o true e x e y q t) ∧
  (∀ x y, rball Q e o x → rball Q e o y →
    ∃ q t, hs_read Q e o false e x e y q t ∧ ¬ SameRow Q t o ∧ ¬ SameRow Q q e) ∧
  (∀ sign a x b y q t, hs_read Q e o sign a x b y q t →
    IntrinsicSum Q q t e ∧ am_star Q e o q q ∧ am_star Q e o t t ∧
    (SameRow Q t o ↔ hs_pair Q e o sign a x b y o) ∧
    (SameRow Q q e ↔ hs_pair Q e o sign a x b y o)) ∧
  (∀ sign a x b y q t l m a' x' b' y', ¬ SameRow Q l o → ¬ SameRow Q m o →
    am_mul Q e o l a a' → am_mul Q e o l x x' → am_mul Q e o m b b' → am_mul Q e o m y y' →
    (hs_read Q e o sign a x b y q t ↔ hs_read Q e o sign a' x' b' y' q t)) ∧
  (∀ sign a x b y q t i, hs_read Q e o sign a x b y q t → hs_pair Q e o sign a x a x i →
    ∃ k c u d v p l, hs_drop Q e o sign a x b y k c u d v ∧
      hs_pair Q e o sign d v c u o ∧ hs_pair Q e o sign c u d v o ∧
      hs_pair Q e o sign c u c u p ∧ hs_pair Q e o sign d v d v l ∧
      IntrinsicSum Q p l i ∧ hs_div Q e o p i t ∧ hs_div Q e o l i q ∧
      (¬ SameRow Q l o → hs_read Q e o sign a x d v t q)) ∧
  (∀ sign A B x y, hp_coords Q e o f A x → hp_coords Q e o f B y →
    ∃ C T z, hp_wedge Q e o A B C ∧ hp_correct Q e o sign C T ∧ hp_coords Q e o f T z ∧
      hs_pair Q e o sign A.1 x T.1 z o ∧ hs_pair Q e o sign B.1 y T.1 z o ∧
      (hp_same Q T (o,o,o) ↔ hp_same Q C (o,o,o))) ∧
  (∀ F G H, hp_axes Q e F → hp_axes Q e G → hp_axes Q e H → ∃ d, hp_det Q e o F G H d) ∧
  (∀ F G H d A B Y i U V Z r, hp_det Q e o F G H d → hp_det Q e o A B Y i →
    hp_mulVec Q e o F G H A U → hp_mulVec Q e o F G H B V → hp_mulVec Q e o F G H Y Z →
    (hp_det Q e o U V Z r ↔ am_mul Q e o d i r)) ∧
  (∀ F G H d, hp_det Q e o F G H d → (SameRow Q d e ↔
    ∀ A B Y U V Z i, hp_det Q e o A B Y i → hp_mulVec Q e o F G H A U →
      hp_mulVec Q e o F G H B V → hp_mulVec Q e o F G H Y Z → hp_det Q e o U V Z i)) ∧
  (∀ sign R, hs_preserves Q e o sign R → hs_defined Q e R →
    ∃ F G H d m, hp_det Q e o F G H d ∧ am_star Q e o d m ∧ am_mul Q e o d m e ∧
      hs_preserves Q e o sign (hp_action Q e o f F G H) ∧
      ∀ S T : X × X, hp_action Q e o f F G H S T ↔ Aligned Q e S.1 ∧ hs_close Q R S T) ∧
  (∀ sign R, hs_reversal Q e o sign R → hs_defined Q e R →
    ∃ F G H d m, hp_det Q e o F G H d ∧ am_star Q e o d m ∧ am_mul Q e o d m e ∧
      hs_preserves Q e o sign (hp_action Q e o f F G H) ∧
      ∀ A B U : X × X, hs_mirror Q e o f A B → (hp_action Q e o f F G H B U ↔ hs_close Q R A U)) ∧
  (∀ sign F G H d m, hp_det Q e o F G H d → hs_preserves Q e o sign (hp_action Q e o f F G H) →
    am_star Q e o d m → am_mul Q e o d m e) ∧
  (∀ sign F G H d A x B y T p U u V v W q Z s m,
    hp_det Q e o F G H d → hs_preserves Q e o sign (hp_action Q e o f F G H) →
    hp_polar Q e o f sign A x B y T p → hp_polar Q e o f sign U u V v W q →
    hp_mulVec Q e o F G H A U → hp_mulVec Q e o F G H B V → hp_mulVec Q e o F G H T Z →
    hp_coords Q e o f Z s → am_star Q e o d m → hp_smul Q e o m Z W ∧ am_mul Q e o m s q) ∧
  (∀ d, (∃ m, am_star Q e o d m ∧ am_mul Q e o d m e) ↔
      ∃ F G H, hp_det Q e o F G H d ∧
        (∀ sign, hs_preserves Q e o sign (hp_action Q e o f F G H)) ∧
        hp_action Q e o f F G H (e,o) (e,o) ∧
        (∀ x, ∃ u, hp_action Q e o f F G H (e,x) (e,u)) ∧
        (∀ u, ∃ x, hp_action Q e o f F G H (e,x) (e,u)) ∧
        (∀ x u y v, hp_action Q e o f F G H (e,x) (e,u) → hp_action Q e o f F G H (e,y) (e,v) →
          (rball Q e o x ↔ rball Q e o u) ∧
          (∀ z, K x y z ↔ K u v z) ∧ (∀ z, L x y z ↔ L u v z))) ∧
  (∃ i j, am_star Q e o i j ∧ am_mul Q e o i j e ∧ ¬ SameRow Q i e ∧ ¬ SameRow Q i j) ∧
  (∀ sign, ¬ ∃ a p, ∀ l z, Aligned Q e l → am_mul Q e o l f z →
    hs_pair Q e o sign a p o z l) ∧
  (∀ sign A B C, hp_axes Q e B → hp_wedge Q e o A B C →
    ∃ T p, hp_correct Q e o sign C T ∧ hp_represents Q e o f sign e C T p ∧
      ∀ Z s, hp_represents Q e o f sign e C Z s → hp_same Q T Z ∧ SameRow Q p s) ∧
  (hp_polar Q e o f false (e,e,o) e (o,o,e) f (e,e,o) e ∧
    ¬ hp_same Q (e,e,o) (o,o,o) ∧ hp_exterior Q e o false e e o f e e o f o ∧
    (¬ ∃ q t, hp_line Q e o false e e o f e e o f q t) ∧
    ∃ q t, hp_line Q e o true e e o f e e o f q t) ∧
  (∀ sign a b c d, Aligned Q e a → Aligned Q e b → Aligned Q e c → Aligned Q e d →
    ∀ x y u v, (∃ q t, hp_line Q e o sign a x b y c u d v q t) ↔
      (¬ hp_exterior Q e o sign a x b y a x b y o) ∧
      (¬ hp_exterior Q e o sign c u d v c u d v o)) ∧
  (∀ sign A x B y T p F u G v Z s,
    hp_polar Q e o f sign A x B y T p → hp_polar Q e o f sign F u G v Z s →
    (∀ r, hp_exterior Q e o sign A.1 x B.1 y F.1 u G.1 v r ↔ hs_pair Q e o sign Z.1 s T.1 p r) ∧
    (∀ q t, hp_line Q e o sign A.1 x B.1 y F.1 u G.1 v q t ↔
      hs_read Q e o sign T.1 p Z.1 s q t) ∧
    (∀ U V W C i j x' y' u' v' q t,
      hp_change Q e o A B U V i → hp_change Q e o F G W C j → ¬ SameRow Q i o → ¬ SameRow Q j o →
      hp_coords Q e o f U x' → hp_coords Q e o f V y' → hp_coords Q e o f W u' → hp_coords Q e o f C v' →
      (hp_line Q e o sign A.1 x B.1 y F.1 u G.1 v q t ↔
        hp_line Q e o sign U.1 x' V.1 y' W.1 u' C.1 v' q t))) ∧
  ∀ A B C, hp_axes Q e A → hp_axes Q e B → hp_wedge Q e o A B C →
    (hp_same Q C (o,o,o) ↔ hp_same Q A (o,o,o) ∨
      ∃ k, am_mul Q e o k A.1 B.1 ∧ am_mul Q e o k A.2.1 B.2.1 ∧ am_mul Q e o k A.2.2 B.2.2)

theorem hs_report (sol : rax_solution Q e K L) : ∃ o f, hs_geometry Q e o f K L := by
  obtain ⟨o,f,M,D,P,w,first,second⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have left := hs_cells_of w (K := K) (sign := true)
    (fun x y => (first x y o).trans (hs_compact_zero w))
  have right := hs_cells_of w (K := L) (sign := false)
    (fun x y => (second x y o).trans (hs_partner_zero w))
  have input := ce_rows.mpr (rax_input.mpr ⟨e,K,L,sol⟩)
  exact ⟨o,f,input,sol,hs_frame_supply w,left,right,hs_exact_gap w first second,
    hs_mirror_law w,fun _ => hs_mirror_total w,hs_affine_mirror w,fun _ _ => hs_mirror_ball w,
    fun _ _ _ _ => hs_whole_mirror w first second,hs_ordered_loss w first second,hs_no_pair_rule w,
    fun _ _ => hs_constant_cells w first second,hs_both_inputs sol,
    fun _ _ => hs_all_presentations sol,hs_face_of sol,
    ⟨hs_resolve_fixed (hs_face_of sol).1,hs_resolve_fixed (hs_face_of sol).2⟩,
    fun _ _ p h d _ _ => hs_interior_test w p h d,
    fun _ _ _ _ _ _ _ _ g p h => ⟨(hs_resolve_solution g p h).1,(hs_resolve_valid g p h).1,
      hs_resolve_twice g p h,hs_fixed_face g p h,hs_fixed_admission g p h,
      fun _ => hs_resolve_unique g p h⟩,
    hs_feedback_package (hs_face_of sol).1 ((hs_common_unit sol).1.mpr am_refl),
    hs_feedback_package (hs_face_of sol).2 ((hs_common_unit sol).2.mpr am_refl),
    fun _ _ p h => ⟨hs_response_admission w p h,hs_contact_exact w p h,hs_cycle_from_links w p h,
      hs_strict_growth w p h,hs_full_observation w p h⟩,
    hs_stationary_trial w,hs_switched_read w,hs_face_order sol,
    hs_mates sol,hs_mate_twice sol,fun _ _ _ _ => hs_single_unique sol,
    fun _ => hs_unit_iff w first,fun _ _ _ => hs_sums_faces w first second,
    fun _ ui => ⟨fun _ _ _ => hs_decode_faces w first second ui,
      fun _ _ => hs_decoded_star w first second ui,fun _ _ _ => hs_decoded_action w first second ui⟩,
    fun _ _ _ _ _ _ _ => hs_comparison_unique w first second,
    ⟨hs_rebuild_kept (hs_face_of sol).1,hs_rebuild_kept (hs_face_of sol).2⟩,
    fun _ => hs_rebuild_restore (hs_face_of sol).1,
    fun _ => hs_rebuild_restore (hs_face_of sol).2,
    fun _ => hs_reversible_iff w,hs_reversible_gap w,fun _ _ _ => hs_reversible_label w,
    hs_all_transport w first second,hs_label_arithmetic w,hs_levels_transport w first second,
    hs_label_admitted w,fun _ => hs_restore_tests w,hs_label_move_both w first second,
    (hs_label_return.mp sol).2,hs_chart_total w,fun _ _ _ _ _ h => hs_chart_boundary w h,
    fun _ _ _ _ _ u h rc => hs_chart_preimage w h rc u,
    ⟨fun x y z => (first x y z).trans (hs_chart_compact w).symm,
      fun x y z => (second x y z).trans (hs_chart_partner w).symm⟩,
    fun _ _ _ _ _ => hs_chart_counts w,hs_sections_exist w,fun _ _ _ _ => hs_section_link w,
    fun _ s l _ _ _ _ _ => hs_chart_one w s l,
    (hs_perp_exists w).elim (fun R h => ⟨R,h.1⟩),
    fun _ h _ _ _ xu uv => hs_motion_twice w h xu uv,
    fun _ h _ _ _ _ _ _ xu yv st ax => hs_motion_scale w h xu yv st ax,
    fun _ h _ _ _ _ xu yv _ => hs_motion_pair w h xu yv,
    fun _ h _ _ _ _ xu yv _ => hs_motion_tables w first second h xu yv,
    fun _ h => ⟨fun x y z => (first x y z).trans (hs_motion_compact w h).symm,
      fun x y z => (second x y z).trans (hs_motion_partner w h).symm⟩,
    hs_motion_from_tables w first second,
    fun _ _ t r _ _ _ _ _ p q l g => hs_turn_anticommute w first second t r p q l g,
    fun _ h _ _ _ _ _ _ xu yv a b => hs_motion_alternating w h xu yv a b,
    hs_column_necessary w first,
    fun _ => (hs_column_select w).trans
      ⟨fun h x y z => (h x y z).trans (first x y z).symm,fun h x y z => (h x y z).trans (first x y z)⟩,
    fun x y z => (first x y z).trans (hs_lengths_exact w).symm,hs_lengths_real w first,
    hs_column_joint w first second,fun _ => hs_column_valid w first second,hs_selective_return w first second,
    ⟨hs_face_group (hs_face_of sol).1,hs_face_group (hs_face_of sol).2⟩,
    hs_same_group sol,
    fun R => ⟨hs_central_both sol R,hs_selected_both sol R⟩,
    hs_center_iff w first second,hs_two_turns w first second,
    fun _ => hs_turn_square w first second,
    fun x y => ⟨hs_group_opposite w first second x y,hs_half_both sol x y⟩,
    hs_group_zero w first second,hs_group_line w first second,
    hs_group_perp w first second,hs_guided_iff w first second,
    hs_group_operations w (hs_group_zero w first second)
      (fun H J => (hs_guided_iff w first second H J).1),
    hs_group_operations w (fun x => (hs_half_both sol x x).symm.trans (hs_group_zero w first second x))
      (fun H J => (hs_guided_iff w first second H J).2),
    hs_group_duality sol,hs_group_twice (hs_face_of sol).1,hs_group_twice (hs_face_of sol).2,
    fun _ all => hs_single_laws w first second all,
    fun _ all => ⟨hs_extend_defined w all,hs_table_iff w first second all,
      hs_table_reverse_iff w first second all,hs_table_rigid w first second all⟩,
    fun _ _ => hs_plane_rigid w,
    hs_mirror_onto w,fun _ _ => hs_reversing_rigid w,fun _ _ => hs_preserving_rigid w,
    fun sign => hs_from_origin w sign o,fun _ _ => hs_axis_exact w,
    fun _ _ _ _ _ _ _ _ _ plus minus => hs_balance_faces w plus ((hs_axis_exact w plus).mp minus),
    fun _ _ => hs_preserves_both w,fun _ _ => hs_reverses_both w,fun _ other _ => hs_no_mixed w other,
    fun _ _ law => ⟨fun _ _ _ _ _ _ => hs_omega_star w law,
      fun _ _ _ _ _ _ _ _ => hs_cross_star w law,fun _ _ _ => hs_packet_iff w law⟩,
    fun _ _ _ _ _ _ _ _ _ _ _ => hs_omega_scale w,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => hs_cross_scale w,
    fun _ _ _ => hs_div_zero w,fun _ _ => hs_anisotropic w,
    fun _ _ => hs_ball w,hs_affine_compact w,fun _ _ => hs_affine_ball w,
    fun _ _ _ _ _ _ _ => hs_laws w,fun _ _ _ _ _ _ _ _ _ _ _ _ _ => hs_projective w,
    fun _ _ _ _ _ _ _ _ => hs_projection w,fun sign _ _ _ _ => hp_construct w sign,
    fun _ _ _ => hp_det_total w,fun _ _ _ _ _ _ _ _ _ _ _ _ => hp_volume_exact w,
    fun _ _ _ _ => hp_volume_fixed w,
    fun _ _ => hp_unitary_of w,fun _ _ => hp_antiunitary_of w,fun _ _ _ _ _ _ => hp_unitary_det w,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => hp_unitary_covariance w,
    hp_joint_phases w first second,hp_live_phase w,
    hp_orientation w,fun sign _ _ _ => hp_riesz_unique w sign,
    hp_boundary_line w,fun sign _ _ _ _ => hp_domain_points w sign,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ a b =>
      ⟨fun _ => hp_lagrange w a b,fun _ _ => hp_line_iff w a b,
       fun _ _ _ _ _ _ _ _ _ _ _ _ => hp_line_basis w a b⟩,
    fun _ _ _ => hp_dependence w⟩

theorem hs_recorded (sol : rax_solution Q e K L) :
    ∃ o f, hs_geometry Q e o f K L ∧ pure_record K (pure_record L (hs_geometry Q e o f K L)) ∧
      ∀ T, pure_chain K L (hs_geometry Q e o f K L) T → T := by
  obtain ⟨o,f,h⟩ := hs_report sol
  exact ⟨o,f,h,(au_both (rax_solution_iff.mp sol)).mpr h,rax_register _ h X Q e K L sol⟩

theorem hs_input : edgeReturn Q ↔
    ∃ e o f K L, hs_geometry Q e o f K L ∧ pure_record K (pure_record L (hs_geometry Q e o f K L)) := by
  constructor
  · intro h
    obtain ⟨e,K,L,s⟩ := rax_input.mp (ce_rows.mp h)
    obtain ⟨o,f,g,r,_⟩ := hs_recorded s
    exact ⟨e,o,f,K,L,g,r⟩
  rintro ⟨_,_,_,_,_,h,_⟩
  exact h.1

/-- Keep the proposed mark in the returned geometry. Witness names for
    the origin and the transverse direction may change under recovery. -/
theorem hs_frame_record :
    (∃ o f R N, hs_frame_input Q e o f R N) ↔
      ∃ o f K L, hs_geometry Q e o f K L ∧
        pure_record K (pure_record L (hs_geometry Q e o f K L)) ∧
        ∀ T, pure_chain K L (hs_geometry Q e o f K L) T → T := by
  constructor
  · intro frame
    obtain ⟨K,L,sol⟩ := hs_frame_support.mp frame
    obtain ⟨o,f,h⟩ := hs_recorded sol
    exact ⟨o,f,K,L,h⟩
  rintro ⟨o,_,_,_,g,_⟩
  exact ⟨o,g.2.2.1⟩

theorem hs_example :
    ∃ (X : Type) (Q : X → X → Prop) (e o f : X) (K L : X → X → X → Prop),
      hs_geometry Q e o f K L ∧ pure_record K (pure_record L (hs_geometry Q e o f K L)) ∧
      ∀ T, pure_chain K L (hs_geometry Q e o f K L) T → T := by
  obtain ⟨X,Q,e,K,L,s,_⟩ := au_exists
  obtain ⟨o,f,h⟩ := hs_recorded (rax_solution_iff.mpr s)
  exact ⟨X,Q,e,o,f,K,L,h⟩

/-- Start from a single unmarked face. At every name of the recovered
    unit, the incidence test orders the tables. The entire report is
    recorded on that ordered pair. -/
theorem hs_face_geometry :
    hs_face K ↔ (∃ i, hs_unit K i) ∧ ∀ i, hs_unit K i → ∃ o f,
      (¬ Links K i i ∧ hs_geometry (Links K) i o f K (hs_mate K) ∧
        pure_record K (pure_record (hs_mate K) (hs_geometry (Links K) i o f K (hs_mate K)))) ∨
      (Links K i i ∧ hs_geometry (Links K) i o f (hs_mate K) K ∧
        pure_record (hs_mate K) (pure_record K (hs_geometry (Links K) i o f (hs_mate K) K))) := by
  constructor
  · intro h
    refine ⟨hs_face_unit h,?_⟩
    intro i u
    rcases hs_face_at h u with ⟨off,s⟩|⟨on,s⟩
    · obtain ⟨o,f,g,r,_⟩ := hs_recorded s
      exact ⟨o,f,.inl ⟨off,g,r⟩⟩
    obtain ⟨o,f,g,r,_⟩ := hs_recorded s
    exact ⟨o,f,.inr ⟨on,g,r⟩⟩
  rintro ⟨⟨i,u⟩,read⟩
  obtain ⟨_,_,cases'⟩ := read i u
  rcases cases' with ⟨_,g,_⟩|⟨_,g,_⟩
  · exact hs_face_runs.mpr ⟨i,.inl g.2.1⟩
  exact hs_face_runs.mpr ⟨i,.inr g.2.1⟩

theorem hs_face_example :
    ∃ (X : Type) (K : X → X → X → Prop), hs_face K ∧
      pure_record K (pure_record (hs_mate K) (hs_face K)) ∧
      ¬ Equivalent (Links K) (Links (hs_mate K)) ∧
      (∀ x y z, hs_mate (hs_mate K) x y z ↔ K x y z) ∧
      (∀ Z T, pure_chain K (hs_mate K) Z T → (T ↔ Z)) := by
  obtain ⟨X,Q,e,K,L,s,_⟩ := au_exists
  have h := (hs_face_of (rax_solution_iff.mpr s)).1
  obtain ⟨_,ne,_,twice⟩ := hs_face_cycle h
  exact ⟨X,K,h,hs_face_self.mp h,ne,twice,fun _ _ => hs_face_chain h⟩

/-- A table passing the unlabelled test gives an ordered solution
    and the recorded geometry, including the fixed table statements. -/
theorem hs_resolved_geometry {Z : X → X → X → X → Prop}
    (w : rw_marked (Links K) e o f M D P)
    (p : rpb_test (Links K) o Z) (h : hs_either (Links K) e o Z K) :
    ∃ j b U V, ((¬ Links K e e ∧ U = hs_resolve K ∧ V = hs_mate (hs_resolve K)) ∨
      (Links K e e ∧ U = hs_mate (hs_resolve K) ∧ V = hs_resolve K)) ∧
      hs_geometry (Links K) e j b U V ∧
      pure_record U (pure_record V (hs_geometry (Links K) e j b U V)) := by
  rcases (hs_resolve_solution w p h).2 with ⟨off,s⟩|⟨on,s⟩
  · obtain ⟨j,b,g,r,_⟩ := hs_recorded s
    exact ⟨j,b,hs_resolve K,hs_mate (hs_resolve K),.inl ⟨off,rfl,rfl⟩,g,r⟩
  obtain ⟨j,b,g,r,_⟩ := hs_recorded s
  exact ⟨j,b,hs_mate (hs_resolve K),hs_resolve K,.inr ⟨on,rfl,rfl⟩,g,r⟩

/-- Recognition of the original binary input needs no orientation
    premise. A switched table first returns to its admitted values. -/
theorem hs_either_input : edgeReturn Q ↔
    ∃ K e o f M D P Z, Equivalent Q (Links K) ∧ rw_marked (Links K) e o f M D P ∧
      rpb_test (Links K) o Z ∧ hs_either (Links K) e o Z K := by
  constructor
  · intro g
    obtain ⟨K,e,o,f,M,D,P,Z,d,w,p,h⟩ := hs_channel_input.mp g
    exact ⟨K,e,o,f,M,D,P,Z,d,w,p,hs_forget_direction h⟩
  rintro ⟨K,e,o,f,M,D,P,Z,d,w,p,h⟩
  have b := (hs_resolve_solution w p h).1
  exact hs_face_input.mpr ⟨hs_resolve K,(hs_resolve_valid w p h).1,
    fun x y => (d x y).trans (b x y)⟩

/-- A nonempty counterexample to classification by the bare
    involution, even with both returning contact geometries. -/
theorem hs_return_counterexample :
    ∃ (X : Type) (Q : X → X → Prop) (K L U : X → X → X → Prop),
      hs_face K ∧ hs_face L ∧ hs_reproduction_gap K U ∧ hs_reproduction_gap L (hs_dual U) ∧
      hs_pattern Q K U ∧ hs_pattern Q L (hs_dual U) ∧
      (∀ x y z, hs_dual (hs_dual U) x y z ↔ U x y z) ∧
      (∀ x y z, hs_rebuild U x y z ↔ K x y z) ∧
      (∀ x y z, hs_rebuild (hs_dual U) x y z ↔ L x y z) ∧
      ¬ Equivalent (Links U) (Links (hs_dual U)) := by
  obtain ⟨X,Q,e,K,L,s,_⟩ := au_exists
  have sol := rax_solution_iff.mpr s
  obtain ⟨_,_,_,_,_,w,k,l⟩ := au_criterion.mp s
  obtain ⟨U,_,_,_,_,_,_,p,q,a,b,r,_⟩ := hs_selective_return w k l
  obtain ⟨valid,other⟩ := hs_face_of sol
  refine ⟨X,Q,K,L,U,valid,other,p,q,a,b,r,
    hs_rebuild_tests valid p.1,hs_rebuild_tests other q.1,?_⟩
  intro d
  exact hs_distinct_inputs sol
    (fun x y => (p.1.2.2.1 x y).trans ((d x y).trans (q.1.2.2.1 x y).symm))

/-- Construct the recorded pair directly on a marked incidence. The
    names in the resulting report may be other representatives. -/
theorem hs_lengths_record (w : rw_marked Q e o f M D P) :
    ∃ a b, hs_geometry Q e a b (hs_from_lengths Q e o) (hs_dual (hs_from_lengths Q e o)) ∧
      pure_record (hs_from_lengths Q e o) (pure_record (hs_dual (hs_from_lengths Q e o))
        (hs_geometry Q e a b (hs_from_lengths Q e o) (hs_dual (hs_from_lengths Q e o)))) ∧
      ∀ T, pure_chain (hs_from_lengths Q e o) (hs_dual (hs_from_lengths Q e o))
        (hs_geometry Q e a b (hs_from_lengths Q e o) (hs_dual (hs_from_lengths Q e o))) T → T :=
  hs_recorded (hs_lengths_solution w)

/-- The constructed witness supplies the marked geometry. No table
    is passed into the new readout. -/
theorem hs_lengths_example :
    ∃ (X : Type) (Q : X → X → Prop) (e o f : X) (M D P : X → X → Prop),
      rw_marked Q e o f M D P ∧
      ∃ a b, hs_geometry Q e a b (hs_from_lengths Q e o) (hs_dual (hs_from_lengths Q e o)) ∧
      pure_record (hs_from_lengths Q e o) (pure_record (hs_dual (hs_from_lengths Q e o))
        (hs_geometry Q e a b (hs_from_lengths Q e o) (hs_dual (hs_from_lengths Q e o)))) ∧
      ∀ T, pure_chain (hs_from_lengths Q e o) (hs_dual (hs_from_lengths Q e o))
        (hs_geometry Q e a b (hs_from_lengths Q e o) (hs_dual (hs_from_lengths Q e o))) T → T := by
  obtain ⟨X,Q,e,K,L,s,_⟩ := au_exists
  obtain ⟨o,f,M,D,P,w,_,_⟩ := au_criterion.mp s
  exact ⟨X,Q,e,o,f,M,D,P,w,hs_lengths_record w⟩

/-- In any comparison plane the scalar criterion is equivalent to a
    recorded solution at its original coordinate mark. -/
theorem hs_field_record (F : Type) [ClaudeModel.Fld F] :
    let Q := (ClaudeModel.Q : ClaudeModel.Pt F → ClaudeModel.Pt F → Prop)
    let e := (ClaudeModel.pe : ClaudeModel.Pt F)
    (∀ a : F, ∃ b : F, b*b = a) ↔
      ∃ o f K L, hs_geometry Q e o f K L ∧
        pure_record K (pure_record L (hs_geometry Q e o f K L)) ∧
        ∀ T, pure_chain K L (hs_geometry Q e o f K L) T → T := by
  intro Q e
  apply Iff.trans _ hs_frame_record
  constructor
  · intro roots
    obtain ⟨R,N,base⟩ := hs_model_base F
    exact ⟨ClaudeModel.po,ClaudeModel.pf,R,N,base,(hs_model_closure F).mpr roots⟩
  rintro ⟨_,_,_,_,_,closed⟩
  exact (hs_model_closure F).mp closed

/-- The constructed complexification supplies a specific carrier for
    the whole recorded geometry without a field parameter. -/
theorem hs_constructed_record :
    let X := ClaudeModel.Pt FieldModel.Euclid.Complex
    let Q := (ClaudeModel.Q : X → X → Prop)
    let e := (ClaudeModel.pe : X)
    ∃ o f K L, hs_geometry Q e o f K L ∧
      pure_record K (pure_record L (hs_geometry Q e o f K L)) ∧
      ∀ T, pure_chain K L (hs_geometry Q e o f K L) T → T :=
  (hs_field_record FieldModel.Euclid.Complex).mp
    ((hs_model_closure FieldModel.Euclid.Complex).mp hs_constructed_closure)

open Release Ordered

/-- Preserve K, its mark and its origin. Only the transverse direction
    may be named differently by the reconstructed geometry. -/
theorem hs_heat_record (r : ReturnsAt K e f o) :
    hs_axis_closure (Links K) e ↔
      ∃ g, pure_record K (pure_record (hs_dual K)
        (hs_geometry (Links K) e o g K (hs_dual K))) := by
  constructor
  · intro closed
    obtain ⟨a,g,h,recall,_⟩ := hs_recorded ((hs_heat_pair r).mp closed)
    obtain ⟨_,_,_,frame⟩ := h.2.2.1
    have eq : a=o := r.spine.pin frame.1.2.1
    exact ⟨g,eq ▸ recall⟩
  rintro ⟨g,recall⟩
  have h := pure_record_read (pure_record_read recall)
  exact (hs_heat_pair r).mpr h.2.1

/-- This comparison uses the same table on both sides. Reading the
    recorded geometry suffices to recover both simultaneous tests. -/
theorem hs_products_record (r : ReturnsAt K e f o) :
    ((∃ d, ordered_products r.spine d) ∧
      ∀ x, ∃ w, Temperature.Response K e f x 3 2 w) ↔
      ∃ g, pure_record K (pure_record (hs_dual K)
        (hs_geometry (Links K) e o g K (hs_dual K))) :=
  (hs_heat_products r).symm.trans (hs_heat_record r)

theorem hs_revisit_record (r : ReturnsAt K e f o) {I : Type} {W : I → X → Prop}
    (fin : ∀ i, Batch (W i))
    (cover : ∀ S : X → Prop, Batch S → ∃ j, ∀ w, S w → W j w) :
    hs_revisit K e W ↔
      ∃ g, pure_record K (pure_record (hs_dual K)
        (hs_geometry (Links K) e o g K (hs_dual K))) :=
  (hs_revisit_iff r fin cover).trans (hs_heat_record r)

/-- After recovery, record the actual inputs and the recovered geometry
    through any further chain of the two recording operations. -/
theorem hs_revisit_fold (r : ReturnsAt K e f o) {I : Type} {W : I → X → Prop}
    (seen : ∀ x, ∃ i, W i e ∧ W i x) (test : hs_revisit K e W) :
    ∃ g, ∀ T, pure_chain K (hs_dual K)
      (ReturnsAt K e f o ∧ (∀ x, ∃ i, W i e ∧ W i x) ∧ hs_revisit K e W ∧
        hs_geometry (Links K) e o g K (hs_dual K)) T → T := by
  have pair := hs_revisit_pair r seen test
  obtain ⟨g,recall⟩ := (hs_heat_record r).mp ((hs_heat_pair r).mpr pair)
  have h := pure_record_read (pure_record_read recall)
  exact ⟨g,fun _ c => (au_chain_iff (rax_solution_iff.mp pair) c).mpr ⟨r,seen,test,h⟩⟩

#print axioms hs_heat_record
#print axioms hs_products_record
#print axioms hs_revisit_record
#print axioms hs_revisit_fold
#print axioms hs_field_record
#print axioms hs_constructed_record
#print axioms hs_lengths_record
#print axioms hs_lengths_example
#print axioms hs_return_counterexample
#print axioms hs_resolved_geometry
#print axioms hs_either_input
#print axioms hs_geometry
#print axioms hs_report
#print axioms hs_recorded
#print axioms hs_input
#print axioms hs_frame_record
#print axioms hs_example
#print axioms hs_face_geometry
#print axioms hs_face_example
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
