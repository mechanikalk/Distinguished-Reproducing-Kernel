import ScriptSignQuadraticMonic

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptSign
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
open NativeIncidencePlane (Power)
open Positive
variable {s g q : X}

/-- With b=ad and c=ag, multiplication by a nonzero a preserves
    the zero set of x²+dx+g in both directions. -/
theorem script_sign_quadratic_scale (p : Spine Q e f o) (ab : Abelian Q e f)
    (na : ¬ Origin Q a) (ad : Times Q e f a d b) (ag : Times Q e f a g c) (x : X) :
    (∃ i l j k, Times Q e f x x i ∧ Times Q e f a i l ∧ Times Q e f b x j ∧
      Plus Q e f l j k ∧ Plus Q e f k c o) ↔
    (∃ i w u, Times Q e f x x i ∧ Times Q e f d x w ∧ Plus Q e f i w u ∧ Plus Q e f u g o) := by
  have op := Seed.moves p.incidence p.moves
  obtain ⟨ra,rd⟩ := product_axes ad
  constructor
  · rintro ⟨i,l,j,k,xx,ai,bx,lj,kc⟩
    obtain ⟨w,dx⟩ := p.product rd (product_axes xx).1
    obtain ⟨u,iw⟩ := op.sum_exists p.origin (product_axis xx) (product_axis dx)
    obtain ⟨v,ug⟩ := op.sum_exists p.origin iw.1 (product_axes ag).2
    obtain ⟨_,au⟩ := p.product ra iw.1
    obtain ⟨_,av⟩ := p.product ra ug.1
    have eq := op.single p.origin (p.left_dist iw ai (commute_reassociate p ad dx bx) au) lj
    have zero := op.single p.origin (p.left_dist ug (eq ▸ au) ag av) kc
    have vo := p.cancel_right na (ab (zero ▸ av : Times Q e f a v o)) (p.times_zero_left ra)
    exact ⟨i,w,u,xx,dx,iw,vo ▸ ug⟩
  rintro ⟨i,w,u,xx,dx,iw,ug⟩
  obtain ⟨l,ai⟩ := p.product ra (product_axis xx)
  obtain ⟨j,aw⟩ := p.product ra (product_axis dx)
  obtain ⟨k,au⟩ := p.product ra iw.1
  exact ⟨i,l,j,k,xx,ai,p.associate ad dx aw,p.left_dist iw ai aw au,
    p.left_dist ug au ag (p.times_zero_right ra)⟩

/-- For ax²+bx+c=0 with a nonzero, the two roots satisfy
    a(u+v)+b=0 and a(uv)=c. No coefficient has to be fixed. -/
theorem script_sign_quadratic_general (r : ReturnsAt K e f o) (joint : positive_joint K)
    (a b c : X) (ra : Radial (Links K) e a) (na : ¬ Origin (Links K) a)
    (rb : Radial (Links K) e b) (rc : Radial (Links K) e c) :
    let Q := Links K
    ∃ u v t w g, Radial Q e u ∧ Radial Q e v ∧
      Plus Q e f u v t ∧ Times Q e f a t w ∧ Plus Q e f b w o ∧
      Times Q e f u v g ∧ Times Q e f a g c ∧
      ∀ x, (∃ i l j k, Times Q e f x x i ∧ Times Q e f a i l ∧ Times Q e f b x j ∧
        Plus Q e f l j k ∧ Plus Q e f k c o) ↔ x=u ∨ x=v := by
  intro Q
  obtain ⟨p,_,ab,_⟩ := geometry r
  obtain ⟨d,rd,da,_⟩ := p.divide_right ra na rb
  obtain ⟨g,rg,ga,_⟩ := p.divide_right ra na rc
  obtain ⟨u,v,t,ru,rv,uv,dt,prod,roots⟩ := script_sign_quadratic_vieta r joint d g rd rg
  obtain ⟨w,aw⟩ := p.product ra uv.1
  exact ⟨u,v,t,w,g,ru,rv,uv,aw,p.left_dist dt (ab da) aw (p.times_zero_right ra),
    prod,ab ga,fun x => (script_sign_quadratic_scale p ab na (ab da) (ab ga) x).trans (roots x)⟩

#print axioms script_sign_quadratic_scale
#print axioms script_sign_quadratic_general
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptSign
