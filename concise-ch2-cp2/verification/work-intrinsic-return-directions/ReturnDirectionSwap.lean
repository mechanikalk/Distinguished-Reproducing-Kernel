import ReturnDirectionBase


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


variable {L : X → X → X → Prop}
variable {s n g : X}

/-- Exchange the two coordinates, applying the recovered scalar to the new first one. -/
def dr_swap (Q : X → X → Prop) (e f a x y : X) :=
  ∃ u v w, Grid Q e f u v x ∧ Times Q e f a v w ∧ Grid Q e f w u y

theorem dr_swap_covers (r : ReturnsAt K e f o) (ra : Radial (Links K) e a)
    (na : ¬ Origin (Links K) a) : Covers (dr_swap (Links K) e f a) := by
  obtain ⟨p,_,ab,_⟩ := geometry r
  constructor
  · intro x
    obtain ⟨u,v,gx⟩ := p.cover x
    obtain ⟨w,av⟩ := p.product ra gx.2.1
    obtain ⟨y,gy⟩ := p.incidence.make p.moves (product_axis av) gx.1
    exact ⟨y,u,v,w,gx,av,gy⟩
  · intro y
    obtain ⟨w,u,gy⟩ := p.cover y
    obtain ⟨v,rv,va,_⟩ := p.divide_right ra na gy.1
    obtain ⟨x,gx⟩ := p.incidence.make p.moves gy.2.1 rv
    exact ⟨x,u,v,w,gx,ab va,gy⟩

/-- The partner exchanges with the adjoint of the inverse multiplier. -/
theorem dr_swap_form (p : Spine Q e f o) (ab : Abelian Q e f)
    (bd : Adjoint Q e f b d) (ad : Times Q e f a d e)
    (xu : dr_swap Q e f a x u) (yv : dr_swap Q e f b y v) :
    ∃ t, Projective.pairing Q e x y t ∧ Projective.pairing Q e u v t := by
  obtain ⟨i,j,w,gx,aj,gu⟩ := xu
  obtain ⟨m,n,l,gy,bn,gv⟩ := yv
  obtain ⟨_,ms⟩ := adjoint_exists p gy.1
  obtain ⟨_,ns⟩ := adjoint_exists p gy.2.1
  obtain ⟨_,im⟩ := p.product gx.1 ms.1
  obtain ⟨_,jn⟩ := p.product gx.2.1 ns.1
  obtain ⟨_,dn⟩ := p.product bd.1 ns.1
  have ls := bd.product p ns bn (ab dn)
  have wl := product_rectangle p ab aj dn ad jn (p.unit_left (product_axis jn))
  have op := Seed.moves p.incidence p.moves
  obtain ⟨t,sum⟩ := op.sum_exists p.origin (product_axis im) (product_axis jn)
  exact ⟨t,pair_grid p gx gy ms ns im jn sum,
    pair_grid p gu gv ls ms wl im (op.commute p.origin sum)⟩

theorem dr_swap_pair (r : ReturnsAt K e f o) (ra : Radial (Links K) e a)
    (na : ¬ Origin (Links K) a) :
    ∃ b, dr_pair K (dr_swap (Links K) e f a) (dr_swap (Links K) e f b) := by
  obtain ⟨p,_,ab,_⟩ := geometry r
  obtain ⟨d,rd,nd,ad,_,_⟩ := p.two_sided_inverse ra na
  obtain ⟨b,db⟩ := adjoint_exists p rd
  refine ⟨b,dr_swap_covers r ra na,dr_swap_covers r db.1 (db.live p nd),?_⟩
  intro x y u v xu yv z
  obtain ⟨_,xy,uv⟩ := dr_swap_form p ab (db.reverse p) ad xu yv
  obtain ⟨_,_,yx,_⟩ := pair_value p y x
  obtain ⟨_,_,vu,_⟩ := pair_value p v u
  obtain rfl := adjoint_unique p (pair_hermitian p xy yx) (pair_hermitian p uv vu)
  exact ⟨⟨fun t => Range.copy_entry r t xy uv,fun t => Range.copy_entry r t uv xy⟩,
    ⟨fun t => Range.copy_entry r t yx vu,fun t => Range.copy_entry r t vu yx⟩⟩

/-- In a live invariant direction the second coordinate cannot vanish.
    Cancelling it in the two eigenvector equations gives the square root. -/
theorem dr_swap_root (r : ReturnsAt K e f o) (nx : ¬ Origin (Links K) x)
    (xy : dr_swap (Links K) e f a x y) (ray : Radial (Links K) x y) :
    ∃ k, Times (Links K) e f k k a := by
  have p := r.spine
  obtain ⟨u,v,w,gx,av,gy⟩ := xy
  obtain ⟨k,sc⟩ := radial_scale p nx ray
  obtain ⟨_,_,ku,kv,gy'⟩ := scaled_axes p gx sc
  obtain ⟨rfl,rfl⟩ := p.incidence.coords p.moves gy gy' (fun _ => Iff.rfl)
  have nv : ¬ Origin (Links K) v := by
    intro zero
    obtain rfl := p.pin zero
    obtain rfl := p.incidence.rays.single kv (p.times_zero_right sc.1)
    exact nx ((p.axis (zero_axis p.origin) (p.labels gx (p.row_zero (zero_axis p.origin)))).symm ▸ p.origin)
  obtain ⟨_,kk⟩ := p.product sc.1 sc.1
  exact ⟨k,p.cancel_right nv (p.associate kk kv ku) av ▸ kk⟩

#print axioms dr_swap
#print axioms dr_swap_covers
#print axioms dr_swap_form
#print axioms dr_swap_pair
#print axioms dr_swap_root
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
