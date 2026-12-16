import ReturnContactSignClassify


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

/-- All pairs satisfy the two recovered adjoint laws. -/
theorem ct_extend (r : ReturnsAt K e f o) {A : Vec3 → Vec3 → Prop}
    (total : ∀ x, ∃ a, A x a) {v : Vec} (live : ¬ ordered_eq2 v (Zc r.spine,Zc r.spine))
    (s t : Bool) :
    let p := r.spine
    let z := Zc p
    ct_samples p A v s t ↔
      (∃ b, A (Ec,z,z) b ∧ ordered_eq2 b.2 v) ∧
      ∀ x a y b, A x a → A y b →
        ct_law p (joint_positive p) s x a y b ∧ ct_law p (joint_negative p) t x a y b := by
  intro p z
  constructor
  · intro obs
    obtain ⟨h,map⟩ := (ct_classify r total live s t).mp obs
    obtain ⟨b,_,_,_,ab,bv,_⟩ := obs
    refine ⟨⟨b,ab,bv⟩,?_⟩
    intro x a y c xa yc
    subst t
    have read := joint_all_pairs r map xa yc
    cases s <;> exact read
  rintro ⟨⟨b,ab,bv⟩,all⟩
  obtain ⟨d,ad⟩ := total (z,Ec,z)
  obtain ⟨j,aj⟩ := total (z,z,Ec)
  obtain ⟨g,ag⟩ := total (z,b.2)
  exact ⟨b,d,j,g,ab,bv,ad,aj,ag,
    fun _ _ xa => ⟨(all _ _ _ _ xa ab).1,(all _ _ _ _ xa ad).1,(all _ _ _ _ xa aj).1⟩,
    (all _ _ _ _ ab ab).2,(all _ _ _ _ ad ad).2,(all _ _ _ _ ad aj).2,
    (all _ _ _ _ aj ad).2,(all _ _ _ _ aj aj).2,(all _ _ _ _ ag ab).2⟩

/-- The reflection recovered from the two forms swaps both signs
    and keeps the same measured displacement. -/
theorem ct_reflect (r : ReturnsAt K e f o) {A : Vec3 → Vec3 → Prop}
    (total : ∀ x, ∃ a, A x a) {v : Vec} (live : ¬ ordered_eq2 v (Zc r.spine,Zc r.spine))
    {s t : Bool} (obs : ct_samples r.spine A v s t) :
    ct_samples r.spine (fun x a => A (mi_reflect r.spine x) a) v t s := by
  obtain ⟨h,map⟩ := (ct_classify r total live s t).mp obs
  subst t
  apply (ct_classify r (A := fun x a => A (mi_reflect r.spine x) a)
    (fun x => total (mi_reflect r.spine x)) live (!s) s).mpr
  refine ⟨?_,?_⟩
  · cases s <;> rfl
  intro x a xa
  refine (ordered_triple (Links K) e).trans (map _ _ xa) ?_
  cases s
  · exact (mi_generators r v x).1
  · exact (mi_generators r v x).2

/-- Given one admissible correspondence, every total relation with
    the same live displacement is admissible precisely when it agrees
    everywhere with that correspondence or its reflected companion. -/
theorem ct_duality (r : ReturnsAt K e f o) {A : Vec3 → Vec3 → Prop}
    (total : ∀ x, ∃ a, A x a) {v : Vec} (live : ¬ ordered_eq2 v (Zc r.spine,Zc r.spine))
    {s t : Bool} (obs : ct_samples r.spine A v s t)
    {B : Vec3 → Vec3 → Prop} (full : ∀ x, ∃ b, B x b) (i j : Bool) :
    let p := r.spine
    ct_samples p B v i j ↔
      (i=s ∧ j=t ∧ ∀ x a b, A x a → B x b → ordered_eq3 a b) ∨
      (i=t ∧ j=s ∧ ∀ x a b, A (mi_reflect p x) a → B x b → ordered_eq3 a b) := by
  intro p
  have T := ordered_triple (Links K) e
  have match' {C : Vec3 → Vec3 → Prop} (all : ∀ x, ∃ a, C x a)
      {m n : Bool} (sign : ct_samples p C v m n) :
      ct_samples p B v m n ↔ ∀ x a b, C x a → B x b → ordered_eq3 a b := by
    obtain ⟨h,d⟩ := (ct_classify r all live m n).mp sign
    constructor
    · intro q x a b xa xb
      exact T.trans (d _ _ xa) (T.symm (((ct_classify r full live m n).mp q).2 _ _ xb))
    intro eq
    refine (ct_classify r full live m n).mpr ⟨h,?_⟩
    intro x b xb
    obtain ⟨a,xa⟩ := all x
    exact T.trans (T.symm (eq _ _ _ xa xb)) (d _ _ xa)
  have l := match' total obs
  have h := match' (C := fun x a => A (mi_reflect p x) a)
    (fun x => total (mi_reflect r.spine x)) (ct_reflect r total live obs)
  constructor
  · intro q
    have a := ((ct_classify r total live s t).mp obs).1
    have b := ((ct_classify r full live i j).mp q).1
    subst t
    subst j
    cases s <;> cases i
    · exact .inl ⟨rfl,rfl,l.mp q⟩
    · exact .inr ⟨rfl,rfl,h.mp q⟩
    · exact .inr ⟨rfl,rfl,h.mp q⟩
    · exact .inl ⟨rfl,rfl,l.mp q⟩
  rintro (⟨rfl,rfl,q⟩|⟨rfl,rfl,q⟩)
  · exact l.mpr q
  · exact h.mpr q

#print axioms ct_extend
#print axioms ct_reflect
#print axioms ct_duality
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

