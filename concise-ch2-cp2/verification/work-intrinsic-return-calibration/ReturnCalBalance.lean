import ReturnCalMetric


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

/-- The measured leg is equivalent to squaring y's height to get x's.
    Equal labels alone leave the numerical equality of heights open. -/
theorem ca_balance (r : ReturnsAt K e f o) (yx : K y x t) (yy : K y y t)
    (hx : Projective.form (Links K) e true x x a)
    (hy : Projective.form (Links K) e true y y b) :
    ca_leg K o x y t ↔ Times (Links K) e f b b a := by
  obtain ⟨p,anc,ab,val⟩ := geometry r
  have read := (read_both p anc ab true val).2
  obtain ⟨q,s,met,unique⟩ := metric_value p anc y x
  have test : ca_leg K o x y t ↔ Times (Links K) e f b s e := by
    constructor
    · rintro ⟨_,_,u,ou,yu⟩
      obtain ⟨_,v⟩ := (read _ _ _).mp yu
      have us := (unique _ _ v).2
      exact us ▸ (base_spread p anc hy).mp ((read _ _ _).mp ou)
    exact fun bs => ⟨yx,yy,s,(read _ _ _).mpr ((base_spread p anc hy).mpr bs),
      (read _ _ _).mpr ⟨q,met⟩⟩
  obtain ⟨z,⟨_,h,_,g,mul⟩,_,inv,_,form,_,star,_,prod,div,_⟩ := met
  obtain ⟨_,_,_,uy⟩ := form_value p true y y
  obtain ⟨_,_,_,ux⟩ := form_value p true x x
  have ba := (p.incidence.projective_times p.moves _ _ _).mp mul
  have den : Times (Links K) e f b a z :=
    ((uy _ h).trans (uy _ hy).symm) ▸ ((ux _ g).trans (ux _ hx).symm) ▸ ba
  have bb := ca_numerator r yx yy hy form star prod
  apply test.trans
  apply (ca_fraction p ab den ((p.incidence.projective_times p.moves _ _ _).mp inv)
    ((p.incidence.projective_times p.moves _ _ _).mp div)).trans
  exact ⟨fun eq => eq ▸ bb,fun sq => p.incidence.rays.single bb sq⟩

/-- A single measured leg at x forces its thermal response. -/
theorem ca_heat (r : ReturnsAt K e f o) (leg : ca_leg K o x y t) :
    ∃ w, Temperature.Response K e f x 3 2 w := by
  obtain ⟨p,anc,_⟩ := geometry r
  obtain ⟨a,_,hx,_⟩ := form_value p true x x
  obtain ⟨b,_,hy,_⟩ := form_value p true y y
  have bb := (ca_balance r leg.1 leg.2.1 hx hy).mp leg
  obtain ⟨_,pair,sum⟩ := hx
  exact (ordered_heat_point r pair ((p.incidence.projective_plus p.moves _ _ _).mp sum)).mpr
    ⟨b,ca_height p anc hy,bb⟩

#print axioms ca_balance
#print axioms ca_heat
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
