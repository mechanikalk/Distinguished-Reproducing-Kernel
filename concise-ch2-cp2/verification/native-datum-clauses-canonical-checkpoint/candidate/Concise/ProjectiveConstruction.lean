import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.CrossProduct

/-!
The existing calibrated projective construction data and its independent
incidence/scaling/validity facts. Public names stay in ProjectiveArithmetic.
No signed-kernel, certificate, or whole-state module is imported here.
The carrier and primitive cross product still use the existing complex field;
this split removes an import cycle, not those mathematical foundations.
-/
noncomputable section
namespace Concise.ProjectiveArithmetic
open Matrix
open scoped BigOperators

/-- Definitionally the same homogeneous carrier used by SignedCarrier. -/
abbrev H := Fin 3 → ℂ

/-- Line coordinates are covectors; incidence uses the bilinear dot pairing. -/
def Incident (p l : H) : Prop := p ⬝ᵥ l = 0

theorem join_incident_left (p q : H) : Incident p (crossProduct p q) :=
  dot_self_cross p q

theorem join_incident_right (p q : H) : Incident q (crossProduct p q) :=
  dot_cross_self p q

/-- Nonzero projective rescaling, also used for line covectors. -/
def Equivalent (v w : H) : Prop := ∃ c : ℂ, c ≠ 0 ∧ w = c • v

theorem equivalent_refl (v : H) : Equivalent v v := ⟨1, one_ne_zero, (one_smul ℂ v).symm⟩

theorem equivalent_nonzero {v w : H} (h : Equivalent v w) : v ≠ 0 ↔ w ≠ 0 := by
  obtain ⟨c, hc, rfl⟩ := h
  simp [hc]

theorem equivalent_cross {p p' q q' : H}
    (hp : Equivalent p p') (hq : Equivalent q q') :
    Equivalent (crossProduct p q) (crossProduct p' q') := by
  obtain ⟨a, ha, rfl⟩ := hp
  obtain ⟨b, hb, rfl⟩ := hq
  refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
  simp only [LinearMap.map_smul, LinearMap.smul_apply, smul_smul]

theorem incident_equivalent {p p' l l' : H}
    (hp : Equivalent p p') (hl : Equivalent l l') :
    Incident p l ↔ Incident p' l' := by
  obtain ⟨a, ha, rfl⟩ := hp
  obtain ⟨b, hb, rfl⟩ := hl
  simp [Incident, smul_dotProduct, dotProduct_smul, smul_eq_mul, ha, hb]

/-- Independent points determine a unique nonzero incident line, up to scale. -/
theorem join_unique {p q l : H} (hpq : crossProduct p q ≠ 0) (hl : l ≠ 0)
    (hpl : Incident p l) (hql : Incident q l) : Equivalent (crossProduct p q) l := by
  classical
  have hz : crossProduct (crossProduct p q) l = 0 := by
    rw [cross_cross_eq_smul_sub_smul, hpl, hql]
    simp
  have hdependent : ¬ LinearIndependent ℂ ![crossProduct p q, l] :=
    fun h => (crossProduct_ne_zero_iff_linearIndependent.mpr h) hz
  rw [LinearIndependent.pair_iff' hpq, not_forall_not] at hdependent
  obtain ⟨c, hc⟩ := hdependent
  refine ⟨c, ?_, hc.symm⟩
  intro hc0
  rw [hc0, zero_smul] at hc
  exact hl hc.symm

theorem meet_incident_left (l m : H) : Incident (crossProduct l m) l := by
  change crossProduct l m ⬝ᵥ l = 0
  rw [dotProduct_comm]
  exact dot_self_cross l m

theorem meet_incident_right (l m : H) : Incident (crossProduct l m) m := by
  change crossProduct l m ⬝ᵥ m = 0
  rw [dotProduct_comm]
  exact dot_cross_self l m

/-- Independent lines determine a unique nonzero incident point, up to scale. -/
theorem meet_unique {l m p : H} (hlm : crossProduct l m ≠ 0) (hp : p ≠ 0)
    (hpl : Incident p l) (hpm : Incident p m) : Equivalent (crossProduct l m) p := by
  apply join_unique hlm hp
  · exact (dotProduct_comm l p).trans hpl
  · exact (dotProduct_comm m p).trans hpm

inductive Kind where
  | point | line

inductive Atom where
  | origin | xInfinity | yInfinity | calibration | left | right

/-- Typed syntax for finite projective constructions. -/
inductive Construction : Kind → Type where
  | atom : Atom → Construction .point
  | join : Construction .point → Construction .point → Construction .line
  | meet : Construction .line → Construction .line → Construction .point

namespace Construction

def eval (ρ : Atom → H) : {k : Kind} → Construction k → H
  | _, .atom a => ρ a
  | _, .join p q => crossProduct (eval ρ p) (eval ρ q)
  | _, .meet p q => crossProduct (eval ρ p) (eval ρ q)

/-- Every node must be a genuine nonzero projective representative. -/
def Valid (ρ : Atom → H) : {k : Kind} → Construction k → Prop
  | _, .atom a => ρ a ≠ 0
  | _, .join p q => Valid ρ p ∧ Valid ρ q ∧ eval ρ (.join p q) ≠ 0
  | _, .meet p q => Valid ρ p ∧ Valid ρ q ∧ eval ρ (.meet p q) ≠ 0

theorem valid_nonzero {ρ : Atom → H} {k : Kind} {e : Construction k}
    (h : Valid ρ e) : eval ρ e ≠ 0 := by
  cases e with
  | atom a => exact h
  | join p q => exact h.2.2
  | meet p q => exact h.2.2

/-- Evaluating a checked construction returns an actual nonzero representative. -/
def realize {ρ : Atom → H} {k : Kind} (e : Construction k) (h : Valid ρ e) :
    {v : H // v ≠ 0} := ⟨eval ρ e, valid_nonzero h⟩

theorem eval_equivalent {ρ σ : Atom → H} (h : ∀ a, Equivalent (ρ a) (σ a))
    {k : Kind} (e : Construction k) : Equivalent (eval ρ e) (eval σ e) := by
  induction e with
  | atom a => exact h a
  | join p q hp hq => exact equivalent_cross hp hq
  | meet p q hp hq => exact equivalent_cross hp hq

/-- Rescaling never turns a legal construction into a degenerate one. -/
theorem valid_equivalent {ρ σ : Atom → H} (h : ∀ a, Equivalent (ρ a) (σ a))
    {k : Kind} (e : Construction k) : Valid ρ e ↔ Valid σ e := by
  induction e with
  | atom a => exact equivalent_nonzero (h a)
  | join p q hp hq =>
      exact and_congr hp (and_congr hq (equivalent_nonzero (eval_equivalent h (.join p q))))
  | meet p q hp hq =>
      exact and_congr hp (and_congr hq (equivalent_nonzero (eval_equivalent h (.meet p q))))

/-- A checked node excludes coincident inputs, by actual linear independence. -/
theorem valid_join_independent {ρ : Atom → H} {p q : Construction .point}
    (h : Valid ρ (.join p q)) : LinearIndependent ℂ ![eval ρ p, eval ρ q] :=
  crossProduct_ne_zero_iff_linearIndependent.mp h.2.2

theorem valid_meet_independent {ρ : Atom → H} {p q : Construction .line}
    (h : Valid ρ (.meet p q)) : LinearIndependent ℂ ![eval ρ p, eval ρ q] :=
  crossProduct_ne_zero_iff_linearIndependent.mp h.2.2

end Construction

open Construction

def O : Construction .point := .atom .origin
def X : Construction .point := .atom .xInfinity
def Y : Construction .point := .atom .yInfinity
def S : Construction .point := .atom .calibration
def A : Construction .point := .atom .left
def B : Construction .point := .atom .right

def xAxis : Construction .line := .join O X
def yAxis : Construction .line := .join O Y
def infinity : Construction .line := .join X Y

/-- Unit points are constructed from the fourth calibrated frame point. -/
def I : Construction .point := .meet (.join Y S) xAxis
def U : Construction .point := .meet (.join S X) yAxis
def upper : Construction .line := .join U X

def raise (p : Construction .point) : Construction .point :=
  .meet upper (.join p Y)

def addRecipe (p q : Construction .point) : Construction .point :=
  .meet (.join (raise q) (.meet (.join U p) infinity)) xAxis

def negRecipe (p : Construction .point) : Construction .point :=
  .meet xAxis (.join U (.meet (.join O (raise p)) infinity))

def mulRecipe (p q : Construction .point) : Construction .point :=
  let diagonal := .meet infinity (.join I U)
  let ordinate := .meet (.join q diagonal) yAxis
  let productPoint := .meet (.join ordinate X) (.join O (raise p))
  .meet xAxis (.join productPoint Y)

def addConstruction : Construction .point := addRecipe A B
def negConstruction : Construction .point := negRecipe A
def subConstruction : Construction .point := addRecipe A (negRecipe B)
def mulConstruction : Construction .point := mulRecipe A B

/-- Explicit calibration of the four frame points, in the actual signed carrier. -/
def frame (p q : H) : Atom → H
  | .origin => ![1, 0, 0]
  | .xInfinity => ![0, 1, 0]
  | .yInfinity => ![0, 0, 1]
  | .calibration => ![1, 1, 1]
  | .left => p
  | .right => q

/-- Coordinate presentation used only to compare the incidence construction. -/
def numberPoint (a : ℂ) : H := ![1, a, 0]

def coordinates (a b : ℂ) : Atom → H := frame (numberPoint a) (numberPoint b)

theorem numberPoint_ne_zero (a : ℂ) : numberPoint a ≠ 0 := by
  intro h
  have := congrFun h 0
  simp [numberPoint] at this

theorem frame_units (a b : ℂ) :
    eval (coordinates a b) I = ![1, 1, 0] ∧
    eval (coordinates a b) U = ![1, 0, 1] := by
  simp [I, U, xAxis, yAxis, O, X, Y, S, eval, coordinates, frame, cross_apply]

/-- The explicit calibration is a genuine projective frame: no three of its
four points are collinear. This choice also fixes the sign/orientation of readout. -/
theorem frame_general_position (p q : H) :
    ¬ Incident (frame p q .origin) (crossProduct (frame p q .xInfinity) (frame p q .yInfinity)) ∧
    ¬ Incident (frame p q .origin) (crossProduct (frame p q .xInfinity) (frame p q .calibration)) ∧
    ¬ Incident (frame p q .origin) (crossProduct (frame p q .yInfinity) (frame p q .calibration)) ∧
    ¬ Incident (frame p q .xInfinity) (crossProduct (frame p q .yInfinity) (frame p q .calibration)) := by
  norm_num [Incident, frame, cross_apply, dotProduct, Fin.sum_univ_succ, Matrix.cons_val_two]

theorem raise_coordinates (a b : ℂ) :
    eval (coordinates a b) (raise A) = ![1, a, 1] := by
  simp [raise, upper, U, yAxis, O, X, Y, S, A, eval, coordinates, frame,
    numberPoint, cross_apply]

/-- All frame joins, all auxiliary joins/meets, and the output are nondegenerate. -/
theorem add_valid (a b : ℂ) : Valid (coordinates a b) addConstruction := by
  simp [addConstruction, addRecipe, raise, upper, U, xAxis, yAxis, infinity,
    O, X, Y, S, A, B, Valid, eval, coordinates, frame, numberPoint, cross_apply,
    Matrix.cons_eq_zero_iff]

theorem neg_valid (a b : ℂ) : Valid (coordinates a b) negConstruction := by
  simp [negConstruction, negRecipe, raise, upper, U, xAxis, yAxis, infinity,
    O, X, Y, S, A, Valid, eval, coordinates, frame, numberPoint, cross_apply,
    Matrix.cons_eq_zero_iff]

theorem sub_valid (a b : ℂ) : Valid (coordinates a b) subConstruction := by
  simp [subConstruction, addRecipe, negRecipe, raise, upper, U, xAxis, yAxis, infinity,
    O, X, Y, S, A, B, Valid, eval, coordinates, frame, numberPoint, cross_apply,
    Matrix.cons_eq_zero_iff]

theorem mul_valid (a b : ℂ) : Valid (coordinates a b) mulConstruction := by
  simp [mulConstruction, mulRecipe, raise, upper, I, U, xAxis, yAxis, infinity,
    O, X, Y, S, A, B, Valid, eval, coordinates, frame, numberPoint, cross_apply,
    Matrix.cons_eq_zero_iff]

theorem frame_equivalent {p p' q q' : H}
    (hp : Equivalent p p') (hq : Equivalent q q') :
    ∀ t, Equivalent (frame p q t) (frame p' q' t) := by
  intro t
  cases t <;> first | exact hp | exact hq | exact equivalent_refl _


end Concise.ProjectiveArithmetic
