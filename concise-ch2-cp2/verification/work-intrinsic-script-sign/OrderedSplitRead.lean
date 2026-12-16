import OrderedBase

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered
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
open Release RayCycle RowsTurn PolarCode
open NativeIncidencePlane (Power)

local notation "Sc" => polar_code_carrier Q e
local notation "Rc" => polar_code_carrier (Links K) e
local notation "eqc" => polar_code_eq

variable {A B C D I T U V W Z : polar_code_carrier Q e}

/-- Real part computed on the recovered codes, using the inverse of two. -/
def ordered_split_trace (p : Spine Q e f o) (T : Sc) :=
  let one := polar_code_one Q e
  polar_code_mul p (polar_code_add p T (polar_code_star p T))
    (polar_code_inv p (polar_code_add p one one))

theorem ordered_split_trace_read (p : Spine Q e f o) (tx : T.val x) :
    (ordered_split_trace p T).val a ↔ HalfTrace Q e f x a := by
  have E := polar_code_one_read Q e
  obtain ⟨d,_,dd,_⟩ :=
    (polar_code_add p (polar_code_one Q e) (polar_code_one Q e)).property
  have two := (polar_code_add_read p E E).mp dd
  have nd : d≠o := fun he => p.not_two ⟨_,p.origin,he ▸ two⟩
  obtain ⟨_,_,hh,_⟩ :=
    (polar_code_inv p (polar_code_add p (polar_code_one Q e) (polar_code_one Q e))).property
  have inv := (polar_code_inv_read p dd nd).mp hh
  obtain ⟨_,_,xx,_⟩ := (polar_code_star p T).property
  obtain ⟨_,_,ss,_⟩ := (polar_code_add p T (polar_code_star p T)).property
  obtain ⟨b,rb,bb,_⟩ := (ordered_split_trace p T).property
  have twice := p.inverse_undo_right inv ((polar_code_mul_read p ss hh).mp bb)
  have h : HalfTrace Q e f x b :=
    ⟨_,_,(polar_code_star_read p tx).mp xx,(polar_code_add_read p tx xx).mp ss,
      p.left_dist two (p.unit_right rb) (p.unit_right rb) twice⟩
  exact ⟨fun v => polar_code_unique bb v ▸ h,fun t => h.unique p t ▸ bb⟩

/-- The predicate names coordinates by their fixedness and their value. -/
def ordered_split_pair (p : Spine Q e f o) (I T A B : Sc) :=
  eqc (polar_code_star p A) A ∧ eqc (polar_code_star p B) B ∧
    eqc (polar_code_add p A (polar_code_mul p I B)) T

theorem ordered_split_fixed_read (p : Spine Q e f o) (aa : A.val a) :
    eqc (polar_code_star p A) A ↔ Adjoint Q e f a a := by
  refine ⟨fun h => (polar_code_star_read p aa).mp ((polar_code_ext.mp h a).mpr aa),?_⟩
  exact fun ad => ⟨_,(polar_code_star_read p aa).mpr ad,aa⟩

theorem ordered_split_read (p : Spine Q e f o) (ii : I.val i) (tx : T.val x)
    (aa : A.val a) (bb : B.val b) :
    ordered_split_pair p I T A B ↔ Cartesian Q e f i x a b := by
  constructor
  · rintro ⟨fa,fb,eq⟩
    obtain ⟨_,_,ib,_⟩ := (polar_code_mul p I B).property
    exact ⟨(ordered_split_fixed_read p aa).mp fa,(ordered_split_fixed_read p bb).mp fb,
      _,(polar_code_mul_read p ii bb).mp ib,
      (polar_code_add_read p aa ib).mp ((polar_code_ext.mp eq x).mpr tx)⟩
  rintro ⟨fa,fb,_,ib,h⟩
  exact ⟨(ordered_split_fixed_read p aa).mpr fa,(ordered_split_fixed_read p bb).mpr fb,
    _,(polar_code_add_read p aa ((polar_code_mul_read p ii bb).mpr ib)).mpr h,tx⟩

#print axioms ordered_split_trace
#print axioms ordered_split_trace_read
#print axioms ordered_split_pair
#print axioms ordered_split_fixed_read
#print axioms ordered_split_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered
