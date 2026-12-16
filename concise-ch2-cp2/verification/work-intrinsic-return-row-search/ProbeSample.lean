import TrackRead
import ProbeCube
import ProbeIndex
import ProbeSignal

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
variable {τ : Nat → Bool}

/-- Both readings are actual table entries with a reciprocal in the partner.
    x is the next input. The high branch reads the low output once more. -/
def pg_pair (Q : X → X → Prop) (e o d : X) (K L : X → X → X → Prop)
    (j : Nat) (a b : X) :=
  ∃ x r s, pi_at Q e o d j.succ x ∧ trm_cell Q e o K L x a r ∧ trm_cell Q e o K L a b s

def pg_sample (Q : X → X → Prop) (e o d : X) (K L : X → X → X → Prop)
    (τ : Nat → Bool) (j : Nat) (x : X) :=
  ∃ a b, pg_pair Q e o d K L j a b ∧
    ((¬ pg_seen τ j) ∧ SameRow Q a x ∨ pg_seen τ j ∧ SameRow Q b x)

def pg_range (Q : X → X → Prop) (e o d : X) (K L : X → X → X → Prop)
    (τ : Nat → Bool) (x : X) := ∃ j, pg_sample Q e o d K L τ j x

/-- A positive approach includes an actual reading above every smaller probe. -/
def pg_reach (Q : X → X → Prop) (e o : X) (S : X → Prop) (s : X) :=
  cq_upper Q e o S s ∧ ∀ z, am_star Q e o z z → ro_less Q e o z s →
    ∃ x, S x ∧ ro_less Q e o z x

theorem pg_least (p : pg_reach Q e o S s) : cq_lub Q e o S s := by
  refine ⟨p.1,?_⟩
  intro t u l
  obtain ⟨x,h,g⟩ := p.2 t u.1 l
  exact u.2 x h g

theorem pg_data (w : rw_marked Q e o f M D P) (read : Concise.ContactInput.readings Q e K L)
    (ee : IntrinsicSum Q e e d) {j : Nat} (p : pg_pair Q e o d K L j a b) :
    ∃ x, pi_at Q e o d j.succ x ∧ ro_positive Q e o x ∧ cq_cube Q e o x a ∧
      cq_cube Q e o a b := by
  obtain ⟨x,r,s,h,xr,as'⟩ := p
  have px := (trq_grow w ee (pi_orbit h)).1
  have xa := ((trm_cell_iff w read px).mp xr).1
  exact ⟨x,h,px,xa,((trm_cell_iff w read (cq_pos w px xa)).mp as').1⟩

theorem pg_total (w : rw_marked Q e o f M D P) (read : Concise.ContactInput.readings Q e K L)
    (ee : IntrinsicSum Q e e d) (j : Nat) : ∃ a b, pg_pair Q e o d K L j a b := by
  obtain ⟨x,ix⟩ := pi_total w ee j.succ
  have px := (trq_grow w ee (pi_orbit ix)).1
  obtain ⟨a,r,h⟩ := trm_cell_total w read px
  obtain ⟨b,s,g⟩ := trm_cell_total w read (cq_pos w px ((trm_cell_iff w read px).mp h).1)
  exact ⟨a,b,x,r,s,ix,h,g⟩

theorem pg_bounds (w : rw_marked Q e o f M D P) (read : Concise.ContactInput.readings Q e K L)
    (ee : IntrinsicSum Q e e d) (dc : cq_cube Q e o d c)
    {j : Nat} (p : pg_pair Q e o d K L j a b) :
    ro_positive Q e o a ∧ ro_positive Q e o b ∧
      ro_less Q e o a d ∧ ro_less Q e o d b ∧ ro_less Q e o b c := by
  obtain ⟨x,h,px,xa,ab⟩ := pg_data w read ee p
  have pa := cq_pos w px xa
  have ad := trq_under w ee (pi_orbit h) xa
  obtain ⟨y,iy,yx⟩ := h
  exact ⟨pa,cq_pos w pa ab,ad,pc_gap w ee (pi_orbit iy) yx xa ab,
    cq_strict w pa (trq_two w ee) ab dc ad⟩

theorem pg_agree (w : rw_marked Q e o f M D P) (read : Concise.ContactInput.readings Q e K L)
    (ee : IntrinsicSum Q e e d) {j : Nat}
    (p : pg_pair Q e o d K L j a b) (q : pg_pair Q e o d K L j u v) :
    SameRow Q a u ∧ SameRow Q b v := by
  obtain ⟨x,h,_,xa,ab⟩ := pg_data w read ee p
  obtain ⟨y,g,_,yu,uv⟩ := pg_data w read ee q
  have au := cq_agree w xa yu (pi_same w ee h g)
  exact ⟨au,cq_agree w ab uv au⟩

theorem pg_strict (w : rw_marked Q e o f M D P) (read : Concise.ContactInput.readings Q e K L)
    (ee : IntrinsicSum Q e e d) {j k : Nat} (jk : j < k)
    (p : pg_pair Q e o d K L j a b) (q : pg_pair Q e o d K L k u v) :
    ro_less Q e o a u ∧ ro_less Q e o b v := by
  obtain ⟨x,h,px,xa,ab⟩ := pg_data w read ee p
  obtain ⟨y,g,py,yu,uv⟩ := pg_data w read ee q
  have au := cq_strict w px py xa yu (pi_order w ee (Nat.succ_lt_succ jk) h g)
  exact ⟨au,cq_strict w (cq_pos w px xa) (cq_pos w py yu) ab uv au⟩

#print axioms pg_pair
#print axioms pg_sample
#print axioms pg_range
#print axioms pg_reach
#print axioms pg_least
#print axioms pg_data
#print axioms pg_total
#print axioms pg_bounds
#print axioms pg_agree
#print axioms pg_strict
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
