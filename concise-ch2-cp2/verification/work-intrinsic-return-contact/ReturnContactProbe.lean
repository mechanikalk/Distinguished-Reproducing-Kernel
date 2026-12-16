import ReturnContactNonzero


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
local notation "eqc" => polar_code_eq
local notation "Vec" => (Rc × Rc)
local notation "Vec3" => (Rc × Rc × Rc)
local notation "Zc" => polar_code_zero
local notation "Ec" => polar_code_one (Links K) e
local notation "ng" => polar_code_neg
local notation "Sc" => polar_code_carrier Q e
local notation "Wc" => (Sc × Sc × Sc)


/-- Compare the squares of the two products at any input with a
    nonzero spatial comparison. The time coordinate is unrestricted. -/
def ct_probe (p : Spine Q e f o) (v w : Sc × Sc) (x : Wc) :=
  let B := ordered_boost p v
  let C := ordered_compact p
  let S := fun z => B (B z)
  let A := fun z => C w (C v z)
  ordered_eq2 (A (A x)).2 (ordered_act p (ng p (polar_code_one Q e)) (S (S x))).2

/-- The central step only uses a nonzero scalar n and a live v.
    The coefficient multiplying w depends on w itself. -/
theorem ct_contraction (r : ReturnsAt K e f o) {v w : Vec} {n : Rc}
    (lv : ¬ ordered_eq2 v (Zc r.spine,Zc r.spine)) (nz : ¬ eqc n (Zc r.spine)) :
    let p := r.spine
    let h := ordered_h p
    let scale := ordered_scale p
    ordered_eq2 (scale (h (scale n w) v) w)
      (scale (ng p Ec) (scale (h (scale n v) v) v)) →
    ∃ a, ordered_phase p a ∧ ordered_eq2 w (scale a v) := by
  intro p h scale obs
  let mul := polar_code_mul p
  let m := h (scale n w) v
  let l := h (scale n v) v
  have R := polar_code_equivalence (Links K) e
  have P := ordered_pair (Links K) e
  obtain ⟨_,_,_,_,assoc,comm,_,_,_,_,_,_,one,_⟩ := polar_code_laws r
  have nl : ¬ eqc l (Zc p) := fun z => ct_nonzero r nz (joint_nonzero r lv)
    (R.trans (R.symm (ordered_h_linear r n v v).1) z)
  have neg : ¬ eqc (ng p Ec) (Zc p) := fun z => one
    (R.trans (R.symm (polar_code_neg_neg r Ec))
      (R.trans (polar_code_opposite p z) (joint_zeros p).2.1))
  have eq := P.trans obs (joint_factor r (ng p Ec) l v)
  have nm := ct_coefficient r lv (ct_nonzero r nl neg) eq
  obtain ⟨a,am,av⟩ := joint_ratio r nm eq
  have move : ordered_eq2 (scale n w) (scale a (scale n v)) :=
    P.trans (ordered_scale_congr p (R.refl n) av)
      (P.trans (joint_factor r n a v) (P.trans (ordered_scale_congr p (comm a n) (P.refl v))
        (P.symm (joint_factor r a n v))))
  have ma : eqc m (mul a l) := R.trans (ordered_h_congr p move (P.refl v))
    (ordered_h_linear r a (scale n v) v).1
  exact ⟨a,mi_root r (joint_scalar_cancel p nl (R.trans (assoc a a l)
    (R.trans (polar_code_prod p (R.refl a) (R.symm ma)) (R.trans am (comm l (ng p Ec)))))),av⟩

theorem ct_extract (r : ReturnsAt K e f o) {v w : Vec} {x : Vec3}
    (nx : ¬ eqc (ordered_h r.spine x.2 v) (Zc r.spine)) (obs : ct_probe r.spine v w x) :
    ∃ a, ordered_phase r.spine a ∧ ordered_eq2 w (ordered_scale r.spine a v) := by
  apply ct_contraction r (ct_live r nx) nx
  exact (ordered_pair (Links K) e).trans
    ((ordered_pair (Links K) e).symm (mi_word_square r w v x).2) obs

#print axioms ct_probe
#print axioms ct_contraction
#print axioms ct_extract
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
