import ReturnUnitSkew
import ReturnUnitRoot
import ReturnUnitVanish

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

/-- Square roots of the self-adjoint commutators suffice here.
In particular, there is no preferred phase or postulated polar decomposition. -/
theorem uc_mixed (p : Spine Q e f o)
    (roots : ∀ t, Adjoint Q e f t t → ∃ r, Times Q e f r r t)
    (sk : ∀ {x a y b}, Adjoint Q e f x a → Plus Q e f x a o →
      Adjoint Q e f y b → Plus Q e f y b o → CommutesAt Q e f x y) : MixedCommute Q e f o := by
  intro a i j aa ij neg
  rcases p.split ij.radial with silent|live
  · obtain rfl := p.pin silent
    exact ⟨_,p.times_zero_right aa.1,p.times_zero_left aa.1⟩
  obtain ⟨u,ai⟩ := p.product aa.1 ij.radial
  obtain ⟨v,ia⟩ := p.product ij.radial aa.1
  obtain ⟨t,tt,vt,anti⟩ := uc_bracket p sk aa ij neg ai ia
  obtain ⟨r,rr⟩ := roots t tt
  have zero : t=o := (uc_root_cases p sk ij neg live tt anti rr).elim
    (fun self => uc_vanish p sk ij neg live self anti rr) id
  have ops := Seed.moves p.incidence p.moves
  have eq := ops.single p.origin (zero ▸ vt : Plus Q e f v o u)
    (ops.plus_zero (product_axis ia) p.origin)
  exact ⟨_,eq ▸ ai,ia⟩

/-- Once the geometric chart supplies roots, testing pairs of simultaneous
line motions suffices. No mixed pair test is supplied. -/
theorem uc_commute (p : Spine Q e f o) (anc : Anchor Q e) (ax : ct_axis Q e o)
    (sep : ∀ x y, SameRow Q x y → x=y)
    (roots : ∀ x, Radial Q e x → ∃ r, Times Q e f r r x)
    (test : ∀ D M, sc_pair Q D D → sc_pair Q M M → rs_natural Q D M) :
    Abelian Q e f := by
  apply uc_abelian p
  · exact uc_mixed p (fun x xx => roots x xx.1) (fun a b c d => uc_skews p anc ax sep test a b c d)
  exact fun a b c d => uc_skews p anc ax sep test a b c d

#print axioms uc_mixed
#print axioms uc_commute
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
