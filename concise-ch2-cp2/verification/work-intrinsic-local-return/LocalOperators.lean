import LocalWords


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

/-- Recover the two generators from the same marked table. No pairing,
    direction, phase or operator is supplied. For nonzero directions
    both signs are necessary. In particular the unit axis is live. -/
theorem lg_operators (d : lg_input K e f o) :
    ∃ r : ReturnsAt K e f o, let p := r.spine
      let H := ordered_h p
      let P := joint_positive p
      let N := joint_negative p
      ¬ ordered_eq2 (E,Z p) (Z p,Z p) ∧
      (¬ ∀ u v, Adjoint (Links K) e f u v → u=v) ∧
      ∃ i : Rc, ordered_phase p i ∧ ordered_products p (ordered_scale p i) ∧
        let G := fun a : A => cond a.1 (ordered_compact p (ordered_scale p i a.2)) (ordered_boost p a.2)
        (∀ v : V, ¬ ordered_eq2 v (Z p,Z p) →
          let w := ordered_scale p i v
          (∀ u, eqc (H u v) (Z p) → eqc (H u w) (Z p)) ∧
          eqc (H v w) (neg p (H w v)) ∧ eqc (H w w) (H v v) ∧
          eqc (ordered_split_trace p (H v w)) (Z p) ∧ ¬ eqc (H v w) (Z p) ∧
          (∀ x, ordered_eq3 (G (true,v) x) (ordered_act p i (G (false,v) x))) ∧
          ∀ c s : Bool, let D := G (c,v)
            ((∀ x y, eqc (P (D x) y) (cond s (neg p (P x (D y))) (P x (D y)))) ↔ s=c) ∧
            ((∀ x y, eqc (N (D x) y) (cond s (neg p (N x (D y))) (N x (D y)))) ↔ s=(!c))) ∧
        ∀ (as' : List A) (x y : W),
          let rev := as'.foldl (fun u a => G a u) y
          let minusP := as'.foldr (fun a b => cond a.1 (!b) b) false
          let minusN := as'.foldr (fun a b => cond a.1 b (!b)) false
          let factor := fun (a : A) (b : Rc) => cond a.1 (mul p i b) b
          let B := fun a : A => ordered_boost p a.2
          eqc (P (as'.foldr G x) y) (cond minusP (neg p (P x rev)) (P x rev)) ∧
          eqc (N (as'.foldr G x) y) (cond minusN (neg p (N x rev)) (N x rev)) ∧
          ordered_eq3 (as'.foldr G x) (ordered_act p (as'.foldr factor E) (as'.foldr B x)) := by
  have frame := lg_frame.mp d
  obtain ⟨_,_,_,_,_,_,_,_,_,_,nonreal,_⟩ := mf_entry frame
  obtain ⟨r,i,ph,prod,pair⟩ := mf_solution frame
  have live : ¬ ordered_eq2 (E,Z r.spine) (Z r.spine,Z r.spine) := by
    intro eq
    have eo := (polar_code_iff (polar_code_one_read (Links K) e) (polar_code_zero_read r.spine)).mp eq.1
    exact r.active (eo.symm ▸ r.spine.origin)
  refine ⟨r,live,nonreal,i,ph,prod,?_⟩
  intro G
  constructor
  · intro v nz
    obtain ⟨perp,orth,norm,trace0,traceLive,_,_,rot,_⟩ := pair v nz
    refine ⟨perp,orth,norm,trace0,traceLive,rot,?_⟩
    intro c s
    cases c
    · exact mf_forced r false nz s
    exact mf_forced r true (mf_live r ph nz) s
  intro as' x y
  have letters (a : A) (u w : W) : joint_read r.spine a.1 u (G a u) w (G a w) := by
    obtain ⟨c,v⟩ := a
    cases c
    · exact joint_realize r false v u w
    exact joint_realize r true (ordered_scale r.spine i v) u w
  obtain ⟨l,h⟩ := lg_reverse r G letters as' x y
  exact ⟨l,h,lg_factor r ph as' x⟩

/-- The same hypotheses recover both kernel tables, growth and
    the response sequence. -/
theorem lg_geometry (d : lg_input K e f o) :
    let Q := Links K
    let L := Dual Q e false
    Start Q e f o ∧ pr_basis Q e f o ∧ Partners K L e f o ∧
    sd_reproduce K L ∧ contact_least Q K e f o ∧ Expands K K ∧
    joint_bound K e f o ∧ ¬ Temperature.Decays K e f 1 1 ∧
    ∀ x (N : Nat), ∃ k : Nat, N ≤ k ∧
      ∃ w, Temperature.Response K e f x (2^(k+1)+1) (2^(k+1)) w := by
  have frame := lg_frame.mp d
  obtain ⟨a,b,c,g,h,j⟩ := mf_geometry frame
  exact ⟨a,b,c,g,h,j,mf_thermal frame⟩

#print axioms lg_operators
#print axioms lg_geometry
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
