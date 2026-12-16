import ReturnCompletionBase
import ReturnCompletionOrder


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
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

theorem lub_add_shift (s : Start Q e f o)
    (l : Plus Q e f a x u) (r : Plus Q e f a y v) :
    NormLess Q e u v ↔ NormLess Q e x y := by
  have d := s.1.spine
  have ops := Seed.moves d.incidence d.moves
  constructor
  · intro lt
    exact lub_lt s ((norm_add_iff d l r).mp (lub_le s lt))
      (fun eq => lt.2 (ops.single d.origin (eq ▸ l) r))
  intro lt
  exact lub_lt s ((norm_add_iff d l r).mpr (lub_le s lt))
    (fun eq => lt.2 (ops.cancel d.origin (eq ▸ l) r))

/-- Given c < x+y, first insert a generated point a between c-y and x,
    then b between c-a and y. Both uses of density stay under negation. -/
theorem lub_add_refine (s : Start Q e f o) (p : lub_dense Q e f o)
    (ax : Adjoint Q e f x x) (ay : Adjoint Q e f y y)
    (ac : Adjoint Q e f c c) (sum : Plus Q e f x y z) (lt : NormLess Q e c z)
    (deny : ∀ a b d, cb_constructible Q e f o a → cb_constructible Q e f o b →
      Plus Q e f a b d → NormLess Q e a x → NormLess Q e b y → NormLess Q e c d → False) :
    False := by
  have l := s.1.spine
  have ops := Seed.moves l.incidence l.moves
  obtain ⟨u,yu⟩ := ops.solve l.origin ay.1 ac.1
  have ux := (lub_add_shift s yu (ops.commute l.origin sum)).mp lt
  apply p (norm_fixed_gap l ay ac yu) ax ux
  intro a ca ua xa
  have aa := cb_real s ca
  obtain ⟨_,ya⟩ := ops.sum_exists l.origin ay.1 aa.1
  obtain ⟨v,av⟩ := ops.solve l.origin aa.1 ac.1
  have vy := (lub_add_shift s av (ops.commute l.origin ya)).mp
    ((lub_add_shift s yu ya).mpr ua)
  apply p (norm_fixed_gap l aa ac av) ay vy
  intro b cb vb by'
  obtain ⟨d,ab⟩ := ops.sum_exists l.origin aa.1 (cb_real s cb).1
  exact deny a b d ca cb ab xa by' ((lub_add_shift s av ab).mpr vb)

theorem lub_add_below (s : Start Q e f o)
    (ax : Adjoint Q e f x x) (ab : Plus Q e f a b d) (sum : Plus Q e f x y z)
    (ha : NormLess Q e a x) (hb : NormLess Q e b y) : NormBelow Q e f d z := by
  have p := s.1.spine
  have ops := Seed.moves p.incidence p.moves
  have rb := ((p.incidence.projective_plus p.moves _ _ _).mpr ab).2.1
  obtain ⟨_,xb⟩ := ops.sum_exists p.origin ax.1 rb
  exact norm_trans p s.from_contact
    ((norm_add_iff p (ops.commute p.origin ab) (ops.commute p.origin xb)).mpr (lub_le s ha))
    ((norm_add_iff p xb sum).mpr (lub_le s hb))

/-- Transfer a strict lower comparison against the sum. The approximants
    and their sum all belong to the original generated correspondence. -/
theorem lub_add_lower (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O)
    (p : lub_dense Q e f o) (m : ge_match Q e f o R E F O T)
    (mx : lub_match Q e f R E F T x x') (my : lub_match Q e f R E F T y y')
    (sum : Plus Q e f x y z) (sum' : Plus R E F x' y' z')
    (cc : T c c') (lt : NormLess Q e c z) : NormLess R E c' z' := by
  have d := t.1.spine
  have az := mx.2.1.add d my.2.1 sum' sum'
  rcases lub_cases k t (cb_real t (m.1 cc).2) az with yes|no
  · exact yes
  apply False.elim
  apply lub_add_refine s p mx.1 my.1 (cb_real s (m.1 cc).1) sum lt
  intro a b w ca cb ab ax by' cw
  obtain ⟨a',aa⟩ := m.2.1 a ca
  obtain ⟨b',bb⟩ := m.2.1 b cb
  obtain ⟨w',ww⟩ := m.2.1 w (cb_add ca cb ab)
  have le := lub_add_below t mx.2.1 ((m.2.2.2.1 aa bb ww).mp ab) sum'
    ((mx.2.2 aa).mp ax) ((my.2.2 bb).mp by')
  exact lub_absurd s cw ((ge_match_order_iff h s t m ww cc).mpr
    (norm_trans d t.from_contact le no))

theorem lub_add_forward (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O)
    (p : lub_dense Q e f o) (q : lub_dense R E F O)
    (m : ge_match Q e f o R E F O T)
    (mx : lub_match Q e f R E F T x x') (my : lub_match Q e f R E F T y y')
    (mz : lub_match Q e f R E F T z z') (sum : Plus Q e f x y z) :
    Plus R E F x' y' z' := by
  have d := t.1.spine
  obtain ⟨w,add⟩ := (Seed.moves d.incidence d.moves).sum_exists d.origin mx.2.1.1 my.2.1.1
  have mw : lub_match Q e f R E F T z w :=
    ⟨mz.1,mx.2.1.add d my.2.1 add add,fun cc =>
      ⟨lub_add_lower h s k t p m mx my sum add cc,
        lub_add_lower k t h s q (cx_reverse m) (lub_flip mx) (lub_flip my) add sum cc⟩⟩
  exact lub_unique k t q m mw mz ▸ add

/-- The comparison defined purely by lower cuts preserves and reflects
    addition, without any assumption of completeness. -/
theorem lub_add (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O)
    (p : lub_dense Q e f o) (q : lub_dense R E F O)
    (m : ge_match Q e f o R E F O T) :
    ir_carry (lub_match Q e f R E F T) (Plus Q e f) (Plus R E F) := by
  intro _ _ _ _ _ _ mx my mz
  exact ⟨lub_add_forward h s k t p q m mx my mz,
    lub_add_forward k t h s q p (cx_reverse m) (lub_flip mx)
      (lub_flip my) (lub_flip mz)⟩

#print axioms lub_add_shift
#print axioms lub_add_refine
#print axioms lub_add_below
#print axioms lub_add_lower
#print axioms lub_add_forward
#print axioms lub_add
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
