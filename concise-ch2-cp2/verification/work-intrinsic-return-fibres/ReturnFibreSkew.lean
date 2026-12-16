import ReturnFibreProgress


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

/-- A no-loss continuation is precisely the presence of a nonzero
    skew-adjoint scalar. Its normalization has not been postulated. -/
theorem fr_skew (r : ReturnsAt K e f o) :
    fr_progress K e f o ↔ ∃ i j, Adjoint (Links K) e f i j ∧
      Plus (Links K) e f i j o ∧ ¬ Origin (Links K) i := by
  apply (fr_progress_iff r).trans
  constructor
  · rintro ⟨_,_,_,_,xy,yx,ne⟩
    obtain ⟨_,i,j,_,ad,sign,nz,_⟩ := direction_of_pair r.spine (Cycle.flip r xy yx) ne
    exact ⟨i,j,ad,sign,nz⟩
  rintro ⟨i,j,ad,sign,nz⟩
  apply positive_sample_move r ad
  intro eq
  subst j
  exact nz (r.spine.double_zero ⟨o,r.spine.origin,sign⟩)

/-- Scale a unit skew direction to the prescribed height at any
    live point where an optimum exists. -/
theorem fr_scale (r : ReturnsAt K e f o) (prod : ∃ d, ordered_products r.spine d)
    (nx : x≠o) (opt : fr_peak K e f o x y)
    (hx : Projective.form (Links K) e true x x c) :
    ∃ i j, Adjoint (Links K) e f i j ∧ Plus (Links K) e f i j o ∧ Times (Links K) e f i j c := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  obtain ⟨a,b,edge⟩ := (Cycle.roots r).mpr ((ordered_full r).mpr prod)
  obtain ⟨ad,one,sign⟩ := (Cycle.output_iff r).mp edge
  obtain ⟨_,ot,_⟩ := fr_read r o x
  obtain ⟨_,oy,_,ss⟩ := (fr_optimum r nx ot).mp ((fr_peak_iff r).mp opt)
  obtain ⟨l,rl,hy,_⟩ := form_value p true y y
  have ll := fr_height r hy hx oy ot ss
  have fl := norm_square_fixed p (ca_height p anc hy)
  obtain ⟨i,la⟩ := p.product rl ad.radial
  obtain ⟨j,lb⟩ := p.product rl ad.1
  exact ⟨i,j,fl.product p ad la (ab lb),p.left_dist sign la lb (p.times_zero_right rl),
    product_rectangle p ab la lb ll one (p.unit_right (product_axis ll))⟩

/-- The same local shape tests growth and the normalized products.
    The latter require one attained optimum at a matching height. -/
theorem fr_normal (r : ReturnsAt K e f o) :
    let Q := Links K
    (∃ d, ordered_products r.spine d) ↔
      ∃ i j c x y, Adjoint Q e f i j ∧ Plus Q e f i j o ∧ Times Q e f i j c ∧
        Projective.form Q e true x x c ∧ x≠o ∧ fr_peak K e f o x y := by
  intro Q
  constructor
  · intro prod
    obtain ⟨x,_,nx,heat⟩ := fr_seed r
    have live : x≠o := fun eq => nx (eq.symm ▸ r.spine.origin)
    obtain ⟨y,h⟩ := (fr_thermal r live).mpr heat
    have peak := (fr_peak_iff r).mpr h
    obtain ⟨c,_,hx,_⟩ := form_value r.spine true x x
    obtain ⟨i,j,ad,sign,ij⟩ := fr_scale r prod live peak hx
    exact ⟨i,j,c,x,y,ad,sign,ij,hx,live,peak⟩
  rintro ⟨i,j,c,x,y,ad,sign,ij,⟨_,xx,add⟩,nx,peak⟩
  obtain ⟨_,heat⟩ := (fr_thermal r nx).mp ⟨y,(fr_peak_iff r).mp peak⟩
  exact (ordered_cycle_products r).mp (pr_heat_cycle r ad sign ij xx
    ((r.spine.incidence.projective_plus r.spine.moves _ _ _).mp add)
    (n:=1) (m:=1) heat)

#print axioms fr_skew
#print axioms fr_scale
#print axioms fr_normal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
