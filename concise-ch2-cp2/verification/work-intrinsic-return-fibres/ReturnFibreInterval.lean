import ReturnFibreHeight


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

variable {n : X}

/-- Every measured compact spread and its complement are represented
    norms. The same unit is used in both comparisons. -/
theorem fr_interval (r : ReturnsAt K e f o) (g : ReadS K x y a) :
    SquareValue (Links K) e f a ∧ NormBelow (Links K) e f a e := by
  obtain ⟨p,anc,ab,ag⟩ := geometry r
  obtain ⟨q,met⟩ := ((read_both p anc ab true ag).2 _ _ _).mp g
  obtain ⟨sq,sa,add⟩ := norm_compact p anc ab met
  exact ⟨sa,q,sq,add⟩

theorem fr_read (r : ReturnsAt K e f o) (x y : X) :
    ∃ a, ReadS K x y a ∧ ∀ b, ReadS K x y b → b=a := by
  obtain ⟨p,anc,ab,ag⟩ := geometry r
  obtain ⟨q,a,met,uniq⟩ := metric_value p anc x y
  have g := (read_both p anc ab true ag).2
  refine ⟨a,(g _ _ _).mpr ⟨q,met⟩,?_⟩
  intro b h
  obtain ⟨_,m⟩ := (g _ _ _).mp h
  exact (uniq _ _ m).2

theorem fr_live (r : ReturnsAt K e f o) (ox : ReadS K o x t) :
    ¬ Origin (Links K) t := by
  obtain ⟨_,_,hx,_⟩ := form_value r.spine true x x
  exact (live_factors r.spine ((r.spine.incidence.projective_times
    r.spine.moves _ _ _).mpr ((fr_base r hx).mp ox)) r.spine.unit).2

/-- Given an endpoint of height a and an admissible first overlap h,
    its reciprocal b lies between the unit and a. The other overlap is b/a. -/
theorem fr_bounds (p : Spine Q e f o) (ab : Abelian Q e f)
    (sa : SquareValue Q e f a) (sh : SquareValue Q e f h)
    (he : NormBelow Q e f h e) (th : NormBelow Q e f t h)
    (at' : Times Q e f a t e) (hk : Times Q e f h k t) :
    ∃ b, Times Q e f b h e ∧ Times Q e f a k b ∧
      NormBelow Q e f e b ∧ NormBelow Q e f b a := by
  have cen : NormsCentral Q e f := unit_central ab
  have ra := (product_axes at').1
  have rh := (product_axes hk).1
  obtain ⟨b,ak⟩ := p.product ra (product_axes hk).2
  have bh := p.associate ak (ab hk) at'
  have sb := square_inverse p cen sh (ab bh)
  have nh := (live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr bh) p.unit).2
  have ke := (norm_mul_iff p cen sh nh hk (p.unit_right rh)).mp th
  exact ⟨b,bh,ak,norm_mul p cen sb bh (p.unit_right (product_axis ak)) he,
    norm_mul p cen sa ak (p.unit_right ra) ke⟩

/-- Since m lies below n = x x†, the squared magnitude of the
    solution of a x† = m lies below m. This supplies the second coordinate. -/
theorem fr_radius (p : Spine Q e f o) (ab : Abelian Q e f)
    (nx : ¬ Origin Q x) (xf : Adjoint Q e f x z) (xz : Times Q e f x z n)
    (sm : SquareValue Q e f m) (mn : NormBelow Q e f m n) :
    ∃ a u l k, Adjoint Q e f a u ∧ Times Q e f a z m ∧ Times Q e f a u l ∧
      SquareValue Q e f k ∧ Plus Q e f l k m := by
  have fm := norm_square_fixed p sm
  have nn := p.product_nonzero nx (xf.live p nx) xz
  obtain ⟨a,ra,az,_⟩ := p.divide_right xf.1 (xf.live p nx) fm.1
  obtain ⟨u,au⟩ := adjoint_exists p ra
  obtain ⟨_,xu⟩ := p.product xf.radial au.1
  obtain rfl := adjoint_unique p (au.product p (xf.reverse p) az xu) fm
  obtain ⟨l,al⟩ := p.product ra au.1
  obtain ⟨_,mm⟩ := p.product fm.1 fm.1
  have ln := product_rectangle p ab al (ab xz) az (ab xu) mm
  obtain ⟨_,nm⟩ := p.product (product_axis xz) fm.1
  have cen : NormsCentral Q e f := unit_central ab
  have sn : SquareValue Q e f n := ⟨_,_,xf,xz⟩
  obtain ⟨k,sk,lk⟩ := (norm_mul_iff p cen sn nn (ab ln) nm).mp
    (norm_mul p cen sm mm (ab nm) mn)
  exact ⟨a,u,l,k,au,az,al,sk,lk⟩

#print axioms fr_interval
#print axioms fr_read
#print axioms fr_live
#print axioms fr_bounds
#print axioms fr_radius
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
