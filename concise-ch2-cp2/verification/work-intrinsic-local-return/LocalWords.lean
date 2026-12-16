import LocalEntry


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

local notation "Rc" => polar_code_carrier (Links K) e
local notation "V" => (Rc × Rc)
local notation "Z" => polar_code_zero
local notation "E" => polar_code_one (Links K) e
local notation "eqc" => polar_code_eq
local notation "neg" => polar_code_neg
local notation "mul" => polar_code_mul
local notation "star" => polar_code_star
local notation "add" => polar_code_add


local notation "W" => (Rc × Rc × Rc)
local notation "A" => (Bool × V)

/-- Move every letter to the other side of its pairing. The right fold
    acts in product order, the left fold in reverse order. A compact
    letter contributes a minus sign for P, a boost for N. -/
theorem lg_reverse (r : ReturnsAt K e f o)
    (G : A → W → W) (g : ∀ a x y, joint_read r.spine a.1 x (G a x) y (G a y))
    (as' : List A) (x y : W) :
    let p := r.spine
    let P := joint_positive p
    let N := joint_negative p
    let rev := as'.foldl (fun u a => G a u) y
    let minusP := as'.foldr (fun a b => cond a.1 (!b) b) false
    let minusN := as'.foldr (fun a b => cond a.1 b (!b)) false
    eqc (P (as'.foldr G x) y) (cond minusP (neg p (P x rev)) (P x rev)) ∧
    eqc (N (as'.foldr G x) y) (cond minusN (neg p (N x rev)) (N x rev)) := by
  let p := r.spine
  have R := polar_code_equivalence (Links K) e
  have toggle (s : Bool) (a b : Rc) (ab : eqc a (cond s (neg p b) b)) :
      eqc (neg p a) (cond (!s) (neg p b) b) := by
    cases s
    · exact polar_code_opposite p ab
    exact R.trans (polar_code_opposite p ab) (polar_code_neg_neg r b)
  induction as' generalizing y with
  | nil => exact ⟨R.refl _,R.refl _⟩
  | cons a tail ih =>
    obtain ⟨c,v⟩ := a
    obtain ⟨l,m⟩ := g (c,v) (tail.foldr G x) y
    obtain ⟨u,w⟩ := ih (G (c,v) y)
    cases c
    · exact ⟨R.trans l u,R.trans m (toggle _ _ _ w)⟩
    exact ⟨R.trans l (toggle _ _ _ u),R.trans m w⟩

/-- Mixed words, with no restriction on order or on their directions.
    Remove each compact flag and multiply the output by the same
    phase once per removed flag. No interchange of directions. -/
theorem lg_factor (r : ReturnsAt K e f o) {i : Rc} (ph : ordered_phase r.spine i)
    (as' : List A) (x : W) :
    let p := r.spine
    let G := fun a : A => cond a.1 (ordered_compact p (ordered_scale p i a.2)) (ordered_boost p a.2)
    let B := fun a : A => ordered_boost p a.2
    let factor := fun (a : A) (b : Rc) => cond a.1 (mul p i b) b
    ordered_eq3 (as'.foldr G x) (ordered_act p (as'.foldr factor E) (as'.foldr B x)) := by
  intro p G B factor
  have R := polar_code_equivalence (Links K) e
  have T := ordered_triple (Links K) e
  induction as' with
  | nil => exact T.symm (ordered_act_one r x)
  | cons a tail ih =>
    obtain ⟨c,v⟩ := a
    let b := tail.foldr factor E
    let y := tail.foldr B x
    have inner := T.trans (ordered_B_congr p v ih) (ordered_commute r b v y)
    cases c
    · exact inner
    have scale := (ordered_pair (Links K) e).refl (ordered_scale p i v)
    exact T.trans (ordered_rotate r ph.1 scale (tail.foldr G x))
      (T.trans (ordered_act_congr p (R.refl i) inner) (ordered_twice r i b (ordered_boost p v y)))

#print axioms lg_reverse
#print axioms lg_factor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
