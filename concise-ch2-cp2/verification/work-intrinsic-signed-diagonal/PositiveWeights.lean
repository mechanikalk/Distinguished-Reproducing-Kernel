import PositiveHeat

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Positive
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o d x y w u v t : X} {a b n m : Nat}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power)

/-- Lift the weight equation at y to the requested index b.
    The equality of exponents converts its first factor to a power
    of the diagonal at x, without extracting any new scalar root. -/
theorem positive_weights_match (r : ReturnsAt K e f o) (xx : K x x d) (yy : K y y t)
    (pow : Power (Links K) e f t m d) (wt : Temperature.Weight K e f y n w)
    (eq : n*b = a*m) : Temperature.Response K e f x a b w := by
  have p := r.spine
  have rep := (Temperature.represented r).mpr wt
  obtain ⟨s,v,ts,wv,bal⟩ := Temperature.lift_response r yy rep b
  obtain ⟨u,du,_,_⟩ := Temperature.powers p (Range.paired_output r xx) a
  obtain ⟨_,_,_,only⟩ := Temperature.powers p (Range.paired_output r yy) (m*a)
  have ts' : Power (Links K) e f t (m*a) s := (eq.trans (Nat.mul_comm a m)) ▸ ts
  have su := (only _ ts').trans (only _ (Temperature.multiply_exponents p pow du)).symm
  exact ⟨rep.1,d,u,v,xx,du,(Nat.one_mul b) ▸ wv,su ▸ bal⟩

theorem positive_weights_response (r : ReturnsAt K e f o) (xx : K x x d) (yy : K y y t)
    (pow : Power (Links K) e f t m d) (wt : Temperature.Weight K e f y n w) :
    Temperature.Response K e f x n m w :=
  positive_weights_match r xx yy pow wt rfl

/-- For positive denominator the response is single-valued even at
    numerator zero. The common powered value reflects both comparisons. -/
theorem positive_weights_unique (r : ReturnsAt K e f o) (hm : 1 ≤ m)
    (hu : Temperature.Response K e f x n m u) (hv : Temperature.Response K e f x n m v) :
    u = v := by
  obtain ⟨p,anc,comm,_⟩ := geometry r
  have nu := Temperature.responsive r hm hu
  have nv := Temperature.responsive r hm hv
  obtain ⟨su,d,c,h,xd,dc,uh,ch⟩ := hu
  obtain ⟨sv,t,k,l,xt,tk,vl,kl⟩ := hv
  obtain rfl := datum_functional r.datum _ _ _ _ xt xd
  obtain ⟨_,_,_,only⟩ := Temperature.powers p (Range.paired_output r xd) n
  obtain rfl := (only _ tk).trans (only _ dc).symm
  have nc := Temperature.live_right p (comm ch) p.unit
  obtain rfl := PencilMoves.cancel_factor p.incidence.rays nc kl ch
  have le := norm_refl p (product_axes ch).2
  exact norm_antisymm p (Range.power_order_reflect p anc comm su sv nv hm uh vl le)
    (Range.power_order_reflect p anc comm sv su nu hm vl uh le)

theorem positive_weights_iff (r : ReturnsAt K e f o) (xx : K x x d) (yy : K y y t)
    (pow : Power (Links K) e f t m d) (hm : 1 ≤ m) :
    Temperature.Weight K e f y n w ↔ Temperature.Response K e f x n m w := by
  refine ⟨positive_weights_response r xx yy pow,?_⟩
  intro resp
  obtain ⟨_,wt,_⟩ := Temperature.weight r y n
  exact positive_weights_unique r hm (positive_weights_response r xx yy pow wt) resp ▸ wt

theorem positive_weights_rigidity (r : ReturnsAt K e f o) (xx : K x x d) (yy : K y y t)
    (pow : Power (Links K) e f t m d) (nx : ¬ Origin (Links K) x)
    (wt : Temperature.Weight K e f y n w) (resp : Temperature.Response K e f x a b w) :
    n*b = a*m :=
  Temperature.rigidity r nx (positive_weights_response r xx yy pow wt) resp

/-- At a noncentral point the indices giving this same weight are
    precisely the solutions of the cross multiplication equation. -/
theorem positive_weights_ratio (r : ReturnsAt K e f o) (xx : K x x d) (yy : K y y t)
    (pow : Power (Links K) e f t m d) (nx : ¬ Origin (Links K) x)
    (wt : Temperature.Weight K e f y n w) :
    Temperature.Response K e f x a b w ↔ n*b = a*m :=
  ⟨positive_weights_rigidity r xx yy pow nx wt,positive_weights_match r xx yy pow wt⟩

#print axioms positive_weights_match
#print axioms positive_weights_response
#print axioms positive_weights_unique
#print axioms positive_weights_iff
#print axioms positive_weights_rigidity
#print axioms positive_weights_ratio
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Positive
