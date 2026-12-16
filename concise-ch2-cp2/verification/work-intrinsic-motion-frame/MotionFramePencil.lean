import MotionFrameEntry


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


theorem mf_hermitian (r : ReturnsAt K e f o) (v w : V) :
    eqc (ordered_h r.spine v w) (star r.spine (ordered_h r.spine w v)) := by
  have R := polar_code_equivalence (Links K) e
  obtain ⟨_,_,_,_,_,comm,one,_⟩ := polar_code_laws r
  have left (a : Rc) := R.trans (comm E a) (one a)
  exact R.trans (R.symm (left _)) (R.trans (R.symm (ordered_h_linear r E v w).1)
    (R.trans (polar_code_terms r v v w E E).1 (left _)))

theorem mf_difference (r : ReturnsAt K e f o) {a b : Rc} :
    eqc (add r.spine a (neg r.spine b)) (Z r.spine) ↔ eqc a b := by
  let p := r.spine
  have R := polar_code_equivalence (Links K) e
  obtain ⟨assoc,comm,zero,opp,_⟩ := polar_code_laws r
  refine ⟨fun h => ?_,fun h => R.trans (polar_code_sum p h (R.refl _)) (opp b)⟩
  have drop := R.trans (comm (neg p b) b) (opp b)
  exact R.trans (R.symm (zero a)) (R.trans (polar_code_sum p (R.refl _) (R.symm drop))
    (R.trans (R.symm (assoc _ _ _))
      (R.trans (polar_code_sum p h (R.refl _)) (R.trans (comm _ _) (zero b)))))

/-- Projective coincidence from a single inclusion of perpendiculars.
    The coefficient is read by projection, with no basis completion. -/
theorem mf_line (r : ReturnsAt K e f o) {v w : V} (live : ¬ ordered_eq2 v (Z r.spine,Z r.spine)) :
    let p := r.spine
    let H := ordered_h p
    (∀ u, eqc (H u v) (Z p) → eqc (H u w) (Z p)) ↔
      ∃ a : Rc, ordered_eq2 w (ordered_scale p a v) := by
  intro p H
  have R := polar_code_equivalence (Links K) e
  have P := ordered_pair (Links K) e
  have perp (u : V) (a : Rc) (h : eqc (H u v) (Z p)) :=
    R.trans (ordered_h_linear r a u v).2
      (R.trans (polar_code_prod p (R.refl _) h) (joint_mul_zero p _).1)
  constructor
  · intro same
    obtain ⟨_,_,_,_,assoc,comm,one,_,inv,_,_,_,_,_,aniso,_⟩ := polar_code_laws r
    let n := H v v
    let a := mul p (H w v) (polar_code_inv p n)
    let y := ordered_scale p a v
    let q := (add p w.1 (neg p y.1),add p w.2 (neg p y.2))
    have proj : eqc (H y v) (H w v) :=
      R.trans (ordered_h_linear r a v v).1 (R.trans (assoc _ _ _)
        (R.trans (polar_code_prod p (R.refl _) (R.trans (comm _ _) (inv n (joint_nonzero r live)))) (one _)))
    have diff (u : V) : eqc (H q u) (Z p) ↔ eqc (H w u) (H y u) := by
      have hh := joint_h_add r (Z p,w) (Z p,neg p y.1,neg p y.2) u
      have flip := R.trans (polar_code_sum p (polar_code_mul_neg r y.1 (star p u.1))
        (polar_code_mul_neg r y.2 (star p u.2))) (R.symm (polar_code_neg_add r _ _))
      have step := R.trans hh (polar_code_sum p (R.refl _) flip)
      exact ⟨fun h => (mf_difference r).mp (R.trans (R.symm step) h),
        fun h => R.trans step ((mf_difference r).mpr h)⟩
    have qv := (diff v).mpr (R.symm proj)
    have rev (u : V) (h : eqc (H q u) (Z p)) :=
      R.trans (mf_hermitian r u q) (R.trans (polar_code_conj p h) (joint_zeros p).1)
    have qq := (diff q).mpr (R.trans (rev w (same q qv)) (R.symm (rev y (perp q a qv))))
    obtain ⟨l,h⟩ := aniso q.1 q.2 qq
    exact ⟨a,(mf_difference r).mp l,(mf_difference r).mp h⟩
  rintro ⟨a,h⟩ u uv
  exact R.trans (ordered_h_congr p (P.refl u) h) (perp u a uv)

#print axioms mf_hermitian
#print axioms mf_difference
#print axioms mf_line
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
