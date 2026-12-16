import ReturnUnitConeBoundary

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

open HistoricalGram
variable {s : mg_side Q e f} {q r : X} {A B C U V W : X × X × X}

/-- Changing a homogeneous representative multiplies its diagonal by
    a live square, preserving both positivity and nullity. -/
theorem mg_cone_rescale (st : Start Q e f o) (aa : mg_form Q e f s A A u)
    (bb : mg_form Q e f s B B v) (sc : hg_scale Q e f k A B) (nk : ¬ Origin Q k) :
    (SquareValue Q e f u ↔ SquareValue Q e f v) ∧ (Origin Q u ↔ Origin Q v) := by
  have p := st.1.spine
  have rk := (product_axes sc.1).1
  obtain ⟨l,adj⟩ := adjoint_exists p rk
  obtain ⟨m,mul⟩ := p.product rk adj.1
  have nm := p.product_nonzero nk (adj.live p nk) mul
  have ru := (mg_adj p aa aa).1
  obtain ⟨t,prod⟩ := p.product ru (product_axis mul)
  have eq := mg_unique p (mg_scaled_norm p (cx_ab st) aa sc adj mul prod) bb
  subst t
  refine ⟨cor_frac_test st ⟨k,l,adj,mul⟩ nm (cx_ab st prod),?_,?_⟩
  · intro zu
    obtain rfl := p.pin zu
    exact p.incidence.rays.single (p.times_zero_left (product_axis mul)) prod ▸ p.origin
  intro zv
  exact (p.split ru).resolve_right (fun nu => p.product_nonzero nu nm prod zv)

/-- Normalizing the leading coordinate determines both the new
    representative and the multiplier uniquely. -/
theorem mg_cone_normalize (p : Spine Q e f o)
    (ha : hg_vector Q e A) (na : ¬ Origin Q A.1) :
    ∃ k a b, ¬ Origin Q k ∧ hg_scale Q e f k A (e,a,b) ∧
      (∀ l C, hg_scale Q e f l A C → C.1=e → l=k ∧ C=(e,a,b)) ∧
      ∃ x, Grid Q e f a b x := by
  obtain ⟨k,rk,nk,_,inv,_⟩ := p.two_sided_inverse ha.1 na
  obtain ⟨a,ma⟩ := p.product rk ha.2.1
  obtain ⟨b,mb⟩ := p.product rk ha.2.2
  have sc : hg_scale Q e f k A (e,a,b) := ⟨inv,ma,mb⟩
  refine ⟨k,a,b,nk,sc,?_,p.incidence.make p.moves (product_axis ma) (product_axis mb)⟩
  intro l C h lead
  have lk := p.cancel_right na (show Times Q e f l A.1 e from lead ▸ h.1) inv
  subst l
  exact ⟨rfl,hg_scale_unique p h sc⟩

/-- Every positive hyperbolic representative has exactly one normalized
    representative. Conversely any live scaling to one preserves positivity. -/
theorem mg_cone_affine (st : Start Q e f o) (side : Plus Q e f e s.val o)
    (ha : hg_vector Q e A) (aa : mg_form Q e f s A A u) :
    (SquareValue Q e f u ∧ ¬ Origin Q u) ↔
      ∃ k a b x v, ¬ Origin Q k ∧ hg_scale Q e f k A (e,a,b) ∧ Grid Q e f a b x ∧
        mg_form Q e f s (e,a,b) (e,a,b) v ∧ SquareValue Q e f v ∧ ¬ Origin Q v ∧
        ∀ l C, hg_scale Q e f l A C → C.1=e → l=k ∧ C=(e,a,b) := by
  have p := st.1.spine
  constructor
  · rintro ⟨su,nu⟩
    obtain ⟨k,a,b,nk,sc,one,x,g⟩ := mg_cone_normalize p ha (mg_cone_leading st side aa su nu)
    have h := (hg_scaled_valid sc).2
    obtain ⟨v,_,bb⟩ := mg_value p s h h
    obtain ⟨squares,zeros⟩ := mg_cone_rescale st aa bb sc nk
    exact ⟨k,a,b,x,v,nk,sc,g,bb,squares.mp su,fun z => nu (zeros.mpr z),one⟩
  rintro ⟨_,_,_,_,_,nk,sc,_,bb,sv,nv,_⟩
  obtain ⟨squares,zeros⟩ := mg_cone_rescale st aa bb sc nk
  exact ⟨squares.mpr sv,fun z => nv (zeros.mp z)⟩

#print axioms mg_cone_rescale
#print axioms mg_cone_normalize
#print axioms mg_cone_affine
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
