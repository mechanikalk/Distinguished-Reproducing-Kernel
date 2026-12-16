import ReturnFibreImprove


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

/-- Even when an optimum is missing there is a starting split. -/
theorem fr_start (r : ReturnsAt K e f o) (x : X) : ∃ d, fr_path K e f o x o d := by
  obtain ⟨t,ot,_⟩ := fr_read r o x
  have p := r.spine
  have rt := (norm_square_fixed p (fr_interval r ot).1).1
  obtain ⟨d,et⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin (.inl rfl) rt
  exact ⟨d,t,e,t,ot,((dg_read r).1 o e).mpr rfl,ot,p.unit_left rt,et⟩

/-- Every split, optimal or otherwise, stays above twice the original
    overlap and below twice the same measured unit. -/
theorem fr_bounded (r : ReturnsAt K e f o) (ox : ReadS K o x t)
    (tt : Plus (Links K) e f t t i) (ee : Plus (Links K) e f e e j)
    (g : fr_path K e f o x y d) :
    NormBelow (Links K) e f i d ∧ NormBelow (Links K) e f d j := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  obtain ⟨v,b,c,xv,oy,yx,bc,sum⟩ := g
  obtain ⟨_,_,only⟩ := fr_read r o x
  obtain rfl := (only v xv).trans (only t ox).symm
  have cen : NormsCentral (Links K) e f := unit_central ab
  obtain ⟨sb,be⟩ := fr_interval r oy
  obtain ⟨sc,ce⟩ := fr_interval r yx
  have tb := norm_mul p cen sb bc (p.unit_right (product_axes bc).1) ce
  have tc := norm_mul p cen sc (ab bc) (p.unit_right (product_axes bc).2) be
  exact ⟨positive_below_add p anc tb tc tt sum,positive_below_add p anc be ce sum ee⟩

theorem fr_single (r : ReturnsAt K e f o) (h : fr_path K e f o x y d)
    (g : fr_path K e f o x y j) : d=j := by
  obtain ⟨_,a,b,_,l,m,_,u⟩ := h
  obtain ⟨_,c,k,_,s,t,_,v⟩ := g
  obtain ⟨_,_,left⟩ := fr_read r o y
  obtain ⟨_,_,right⟩ := fr_read r y x
  obtain rfl := (left c s).trans (left a l).symm
  obtain rfl := (right k t).trans (right b m).symm
  exact (Seed.moves r.spine.incidence r.spine.moves).single r.spine.origin u v

/-- If no response exists, a strict improvement is always possible. -/
theorem fr_step (r : ReturnsAt K e f o) (nx : x≠o)
    (gap : ∀ w, ¬ Temperature.Response K e f x 3 2 w)
    (g : fr_path K e f o x y d) :
    ∃ z j, fr_path K e f o x z j ∧ NormBelow (Links K) e f j d ∧ j≠d := by
  obtain ⟨_,_,_,ox,oy,yx,bc,sum⟩ := g
  refine fr_improve r nx ox oy yx bc sum ?_
  intro eq
  obtain ⟨p,anc,_⟩ := geometry r
  obtain ⟨_,_,hx,_⟩ := form_value p true x x
  obtain ⟨b,_,hy,_⟩ := form_value p true y y
  have bb := fr_height r hy hx oy ox (eq.symm ▸ bc)
  obtain ⟨_,pair,add⟩ := hx
  obtain ⟨w,resp⟩ := (ordered_heat_point r pair
    ((p.incidence.projective_plus p.moves _ _ _).mp add)).mpr ⟨b,ca_height p anc hy,bb⟩
  exact (gap w) resp

#print axioms fr_start
#print axioms fr_bounded
#print axioms fr_single
#print axioms fr_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
