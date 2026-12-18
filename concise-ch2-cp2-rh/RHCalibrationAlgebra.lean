import RHFrameDirection

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

/-- The blank names and row equivalence use directions and their
    comparisons alone. -/
def CalBlank (A : X → X → Prop) (x : X) := ∀ t, A x t

def CalRow (E : X → X → X → Prop) (x y : X) := ∀ k, E k x y

/-- Read addition through every total table with a neutral blank and
    compatible comparisons in each nonblank direction. -/
def CalProbe (A : X → X → Prop) (E T : X → X → X → Prop) :=
  (∀ x y, ∃ z, T x y z) ∧
  (∀ {o}, CalBlank A o → ∀ x, T o x x ∧ T x o x) ∧
  ∀ {k x u y v z t}, ¬ CalBlank A k → E k x u → E k y v →
    T x y z → T u v t → E k z t

def CalAdd (A : X → X → Prop) (E : X → X → X → Prop) (x y z : X) :=
  ∃ T, CalProbe A E T ∧ T x y z

/-- A total action fixing the blank and sending the unit to a
    determines the product by a. -/
def CalMul (A : X → X → Prop) (E : X → X → X → Prop) (e o a x y : X) :=
  ∃ N : X → X → Prop, (∀ p, ∃ q, N p q) ∧
    (∀ {k p q r s}, ¬ CalBlank A k → N p r → N q s → E k p q → E k r s) ∧
    N o o ∧ N e a ∧ N x y

theorem calibration_blank (w : rw_marked Q e o f M D P) :
    (∀ t, Contact.A Q x t) ↔ Origin Q x := by
  constructor
  · intro all i xi
    obtain ⟨l,nl,_,quiet⟩ := af_partner w (show ¬ Origin Q x from fun h => h i xi)
    have same : Same Q x l o := fun t rt =>
      ⟨fun lt => (quiet t rt lt).elim,fun ot => (ra_origin w t ot).elim⟩
    have eq := (frame_directional w.1).mpr same
    exact nl (fun t lt => ra_origin w t ((eq t (all t)).mp lt))
  exact fun blank _ => .inr (fun ⟨i,xi,_⟩ => blank i xi)

theorem calibration_row :
    CalRow (Contact.Agree Q) x y ↔ SameRow Q x y := (Contact.whole Q x y).symm

variable {A : X → X → Prop} {E T : X → X → X → Prop}

theorem calibration_probe (blank : ∀ x, CalBlank A x ↔ Origin Q x)
    (read : ∀ k x y, E k x y ↔ Same Q k x y) :
    CalProbe A E T ↔ ProbeSum Q T := by
  constructor
  · rintro ⟨total,zero,pass⟩
    refine ⟨total,fun {o} h => zero ((blank o).mpr h),?_⟩
    intro k x u y v z t nk xu yv xyz uvt
    exact (read k z t).mp (pass (fun h => nk ((blank k).mp h))
      ((read k x u).mpr xu) ((read k y v).mpr yv) xyz uvt)
  intro g
  refine ⟨g.total,fun {o} h => g.zero ((blank o).mp h),?_⟩
  intro k x u y v z t nk xu yv xyz uvt
  exact (read k z t).mpr (g.compatible (fun h => nk ((blank k).mpr h))
    ((read k x u).mp xu) ((read k y v).mp yv) xyz uvt)

theorem calibration_add_of (blank : ∀ x, CalBlank A x ↔ Origin Q x)
    (read : ∀ k x y, E k x y ↔ Same Q k x y) :
    CalAdd A E x y z ↔ IntrinsicSum Q x y z :=
  ⟨fun ⟨T,p,h⟩ => ⟨T,(calibration_probe blank read).mp p,h⟩,
   fun ⟨T,p,h⟩ => ⟨T,(calibration_probe blank read).mpr p,h⟩⟩

theorem calibration_mul_of (w : rw_marked Q e o f M D P)
    (blank : ∀ x, CalBlank A x ↔ Origin Q x) (read : ∀ k x y, E k x y ↔ Same Q k x y) :
    CalMul A E e o a x y ↔ am_mul Q e o a x y := by
  apply Iff.trans _ (ad_iff w (an_group w)).symm
  constructor
  · rintro ⟨N,total,pass,oo,ea,xy⟩
    refine ⟨N,total,?_,oo,ea,xy⟩
    intro k p q r s nk pr qs pq
    exact (read k r s).mp (pass (fun h => nk ((blank k).mp h)) pr qs ((read k p q).mpr pq))
  rintro ⟨N,total,pass,oo,ea,xy⟩
  refine ⟨N,total,?_,oo,ea,xy⟩
  intro k p q r s nk pr qs pq
  exact (read k r s).mpr (pass (fun h => nk ((blank k).mpr h)) pr qs ((read k p q).mp pq))

theorem calibration_add (w : rw_marked Q e o f M D P) :
    CalAdd (Contact.A Q) (Contact.Agree Q) x y z ↔ IntrinsicSum Q x y z :=
  calibration_add_of (fun _ => calibration_blank w) (fun _ _ _ => frame_directional w.1)

theorem calibration_mul (w : rw_marked Q e o f M D P) :
    CalMul (Contact.A Q) (Contact.Agree Q) e o a x y ↔ am_mul Q e o a x y :=
  calibration_mul_of w (fun _ => calibration_blank w) (fun _ _ _ => frame_directional w.1)

#print axioms CalBlank
#print axioms CalRow
#print axioms CalProbe
#print axioms CalAdd
#print axioms CalMul
#print axioms calibration_blank
#print axioms calibration_row
#print axioms calibration_probe
#print axioms calibration_add_of
#print axioms calibration_mul_of
#print axioms calibration_add
#print axioms calibration_mul
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
