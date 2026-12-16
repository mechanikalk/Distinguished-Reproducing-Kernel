import ReturnMeetTower

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

variable {r : X}

/-- Suppose t is self-adjoint, anticommutes with a nonzero skew i,
and t = r². The skew difference k = r − r* commutes with t.
Then kt is skew as well. If k is live, cancellation forces i to
commute with t. If k vanishes the root is self-adjoint. -/
theorem uc_root_cases (p : Spine Q e f o)
    (sk : ∀ {x a y b}, Adjoint Q e f x a → Plus Q e f x a o →
      Adjoint Q e f y b → Plus Q e f y b o → CommutesAt Q e f x y)
    (ij : Adjoint Q e f i j) (z : Plus Q e f i j o) (ni : ¬ Origin Q i)
    (tt : Adjoint Q e f t t)
    (anti : ∀ x y, Times Q e f t i x → Times Q e f i t y → Plus Q e f x y o)
    (rr : Times Q e f r r t) : Adjoint Q e f r r ∨ t=o := by
  have ops := Seed.moves p.incidence p.moves
  have rt := (product_axes rr).1
  obtain ⟨b,rb⟩ := adjoint_exists p rt
  obtain ⟨_,bb⟩ := p.product rb.1 rb.1
  have bb : Times Q e f b b t := adjoint_unique p (rb.product p rb rr bb) tt ▸ bb
  obtain ⟨_,tr⟩ := p.product rt tt.1
  obtain ⟨_,tb⟩ := p.product rb.1 tt.1
  have cr : CommutesAt Q e f t r := ⟨_,p.associate rr rr tr,tr⟩
  have cb : CommutesAt Q e f t b := ⟨_,p.associate bb bb tb,tb⟩
  obtain ⟨k,bk⟩ := ops.solve p.origin rb.1 rt
  have rk := ((p.incidence.projective_plus p.moves _ _ _).mpr bk).2.1
  rcases p.split rk with zero|nk
  · obtain rfl := p.pin zero
    have eq := ops.single p.origin (ops.plus_zero rb.1 p.origin) bk
    exact .inl (eq ▸ rb)
  obtain ⟨d,kd⟩ := adjoint_exists p rk
  obtain ⟨_,rd⟩ := ops.sum_exists p.origin rt kd.1
  obtain rfl := adjoint_unique p rb ((rb.reverse p).add p kd bk rd)
  obtain ⟨_,sum⟩ := ops.sum_exists p.origin rk kd.1
  have kz := ops.cancel p.origin (add_chain p bk sum rd) (ops.plus_zero rb.1 p.origin)
  have zero : Plus Q e f k d o := kz ▸ sum
  obtain ⟨_,tk,kt⟩ := commute_remainder p bk cb cr
  obtain ⟨_,td⟩ := p.product tt.1 kd.1
  have neg := p.left_dist zero tk td (p.times_zero_right tt.1)
  have ic := sk ij z (kd.product p tt kt td) neg
  obtain ⟨_,it,ti⟩ := commute_factor p nk kt (sk ij z kd zero) ic
  have gone := p.pin (p.double_zero ⟨_,p.origin,anti _ _ ti it⟩)
  exact .inr (p.cancel_right ni (gone ▸ ti) (p.times_zero_left ij.radial))

#print axioms uc_root_cases
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
