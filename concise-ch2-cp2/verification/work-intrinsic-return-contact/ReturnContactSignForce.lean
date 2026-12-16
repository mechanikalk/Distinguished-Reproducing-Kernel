import ReturnContactSign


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

/-- With the signs resolved, the five remaining readings suffice
    to propagate the observations to the entire correspondence. -/
theorem ct_force (r : ReturnsAt K e f o) {A : Vec3 → Vec3 → Prop}
    {v : Vec} {s : Bool} (obs : ct_samples r.spine A v s (!s)) :
    ∀ x a, A x a → ordered_eq3 a (joint_generator r.spine s v x) := by
  obtain ⟨b,d,j,_,ab,bv,ad,aj,_,pos,bb,dd,dj,jd,jj,_⟩ := obs
  let p := r.spine
  let z := Zc p
  let u := (Ec,z,z)
  let l := (z,Ec,z)
  let h := (z,z,Ec)
  let P := joint_positive p
  let G := joint_generator p s v
  have T := ordered_triple (Links K) e
  have V := ordered_pair (Links K) e
  have R := polar_code_equivalence (Links K) e
  have pair {x a y c : Vec3} (pp : ct_law p P s x a y c)
      (nn : ct_law p (joint_negative p) (!s) x a y c) : joint_read p s x a y c := by
    cases s <;> exact ⟨pp,nn⟩
  have col {x a y c : Vec3} (read : ct_law p P s x a y c)
      (eq : ordered_eq3 c (G y)) : eqc (P a y) (P (G x) y) := by
    have q := (joint_congr p (T.refl x) eq).1
    have w := (joint_realize r s v x y).1
    refine R.trans read (R.trans ?_ (R.symm w))
    cases s
    · exact q
    · exact polar_code_opposite p q
  have pin : ordered_eq3 b (G u) := by
    have zero := joint_clash r (pair (pos _ _ ab).1 bb) (.inl (joint_time r b))
    exact T.trans ⟨R.trans (R.symm (joint_axes r b).1) zero,bv⟩ (T.symm (joint_at_base r s v))
  have spatial {w : Vec} {a : Vec3} (xa : A (z,w) a)
      (n : ct_law p (joint_negative p) (!s) (z,w) a l d)
      (m : ct_law p (joint_negative p) (!s) (z,w) a h j) : ordered_eq3 a (G (z,w)) := by
    obtain ⟨x,y,t⟩ := pos _ _ xa
    have first := joint_clash r (pair y n)
      (.inr ⟨(joint_spatial r a (Ec,z)).1,(joint_spatial r d w).2⟩)
    have last := joint_clash r (pair t m)
      (.inr ⟨(joint_spatial r a (z,Ec)).1,(joint_spatial r j w).2⟩)
    obtain ⟨f,g,i⟩ := joint_axes r a
    exact ⟨R.trans (R.symm f) (R.trans (col x pin) (joint_axes r (G (z,w))).1),
      V.trans ⟨R.trans (R.symm g) first,R.trans (R.symm i) last⟩
        (V.symm (joint_at_space r s v w))⟩
  have left := spatial ad dd dj
  have right := spatial aj jd jj
  intro x a xa
  obtain ⟨w,y,t⟩ := pos _ _ xa
  obtain ⟨f,g,i⟩ := joint_axes r a
  obtain ⟨F,H,I⟩ := joint_axes r (G x)
  exact ⟨R.trans (R.symm f) (R.trans (col w pin) F),
    R.trans (R.symm g) (R.trans (col y left) H),R.trans (R.symm i) (R.trans (col t right) I)⟩

#print axioms ct_force
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

