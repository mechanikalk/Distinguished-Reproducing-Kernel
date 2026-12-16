import ReturnContactSignDual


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

/-- A pair of boosts cannot reverse the square on a live direction.
    Taking the inner product with the direction makes a sum of norms vanish. -/
theorem ct_no_square (r : ReturnsAt K e f o) {v w : Vec}
    (live : ¬ ordered_eq2 v (Zc r.spine,Zc r.spine)) :
    let p := r.spine
    let x := (Zc p,v)
    let B := ordered_boost p v
    let D := ordered_boost p w
    ¬ ordered_eq2 (D (D x)).2 (ordered_scale p (ng p Ec) (B (B x)).2) := by
  intro p x B D eq
  let H := ordered_h p
  let N := fun a => polar_code_mul p a (polar_code_star p a)
  have R := polar_code_equivalence (Links K) e
  have P := ordered_pair (Links K) e
  obtain ⟨_,_,_,sub,_,comm,unit,_,_,_,_,_,_,_,aniso,_⟩ := polar_code_laws r
  have norm (u : Vec) :
      eqc (H v (ordered_scale p (H v u) u)) (N (H v u)) :=
    R.trans (ordered_h_linear r (H v u) v u).2 (comm _ _)
  have neg (u : Vec) : eqc (H v (ordered_scale p (ng p Ec) u)) (ng p (H v u)) :=
    R.trans (ordered_h_linear r (ng p Ec) v u).2
      (R.trans (polar_code_prod p (R.trans (polar_code_star_neg r Ec)
        (polar_code_opposite p (joint_zeros p).2.2)) (R.refl _))
        (R.trans (polar_code_mul_neg r Ec _) (polar_code_opposite p (R.trans (comm _ _) (unit _)))))
  have op := R.trans (R.symm (norm w)) (R.trans (ordered_h_congr p (P.refl v) eq)
    (R.trans (neg _) (polar_code_opposite p (norm v))))
  exact joint_nonzero r live (aniso (H v v) (H v w)
    (R.trans (polar_code_sum p (R.refl _) op) (sub _))).1

/-- The product readings force one generator of each kind without
    specifying either kind in advance. They also force the phase. -/
theorem ct_products (r : ReturnsAt K e f o) {v w : Vec}
    (live : ¬ ordered_eq2 v (Zc r.spine,Zc r.spine)) (s t : Bool) :
    let p := r.spine
    let x := (Zc p,v)
    let B := joint_generator p s v
    let C := joint_generator p t w
    let M := ordered_scale p (ng p Ec)
    ordered_eq2 (C (B x)).2 (B (C x)).2 →
    ordered_eq2 (C (C x)).2 (M (B (B x)).2) →
      t = !s ∧ ∃ a, ordered_phase p a ∧ ordered_eq2 w (ordered_scale p a v) := by
  intro p x B C M mix sq
  have R := polar_code_equivalence (Links K) e
  have P := ordered_pair (Links K) e
  let F := fun u : Vec => (ng p u.1,ng p u.2)
  have flip {u y : Vec} (h : ordered_eq2 u y) : ordered_eq2 (F u) (F y) :=
    ⟨polar_code_opposite p h.1,polar_code_opposite p h.2⟩
  have drop (u : Vec) : ordered_eq2 (F (F u)) u :=
    ⟨polar_code_neg_neg r _,polar_code_neg_neg r _⟩
  have turn (u y : Vec) :
      ordered_eq2 (ordered_scale p (ng p (ordered_h p v u)) y)
        (F (ordered_scale p (ordered_h p v u) y)) :=
    ⟨polar_code_mul_neg r _ _,polar_code_mul_neg r _ _⟩
  obtain ⟨_,_,_,_,_,comm,unit,_⟩ := polar_code_laws r
  have neg (a : Rc) : eqc (polar_code_mul p (ng p Ec) a) (ng p a) :=
    R.trans (polar_code_mul_neg r _ _) (polar_code_opposite p (R.trans (comm _ _) (unit a)))
  have scale (u : Vec) : ordered_eq2 (M u) (F u) := ⟨neg _,neg _⟩
  have undo := P.trans (scale (ordered_scale p (ng p (ordered_h p v v)) v))
    (P.trans (flip (turn v v)) (drop _))
  cases s <;> cases t
  · exact (ct_no_square r (w := w) live sq).elim
  · exact ⟨rfl,(joint_phase r (w := w) live (Zc p)).mp ⟨mix,sq⟩⟩
  · refine ⟨rfl,(joint_phase r (w := w) live (Zc p)).mp ⟨?_,?_⟩⟩
    · exact P.trans (P.symm (drop _))
        (P.trans (flip (P.trans (P.symm (turn v w)) mix)) (P.symm (turn w v)))
    exact P.trans (turn w w)
      (P.trans (flip (P.trans sq undo)) (P.symm (scale _)))
  apply (ct_no_square r (w := w) live ?_).elim
  exact P.trans (P.symm (drop _))
    (P.trans (flip (P.trans (P.symm (turn w w)) (P.trans sq undo))) (P.symm (scale _)))

#print axioms ct_no_square
#print axioms ct_products
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

