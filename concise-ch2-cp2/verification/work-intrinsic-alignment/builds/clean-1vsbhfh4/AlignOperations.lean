import AlignBase

/- Pair the operation graphs at each numeral. The two tail estimates
   are independent, and each common sample is chosen only at that index. -/
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Plus Times Conjugate)

variable {X Y : Type} {Q : X → X → Prop} {R : Y → Y → Prop}
variable {e f i x y z : X} {l m j' p q t' : Y}

theorem Approx.finite (g : Approx Q e f i R l m j' x p)
    (h : Three Q e f i) (k : Three R l m j') (m1 : Mobile Q e f i) :
    Continuity.Finite Q e f x := by
  obtain ⟨_,_,lim,_,common⟩ := g
  obtain ⟨a,ma,test⟩ := take_sample m1 (at_end lim (pos_unit m1))
  obtain ⟨n,na⟩ := (Flow.mark_iff_numeral h a).mp ma
  obtain ⟨b,nb⟩ := CodeDraw.number k n
  obtain ⟨_,_,draw,_,pair⟩ := common n a b na nb
  have sample := (Flow.site_drawn h _).mpr (pair.drawn h)
  exact finite_near m1 (site_finite m1 (Basis.intrinsic_iff.mpr h).turning sample)
    (pos_unit m1) (ball_reverse m1 (pos_unit m1) (test _ draw))

theorem Approx.add (g : Approx Q e f i R l m j' x p) (a : Approx Q e f i R l m j' y q)
    (h : Three Q e f i) (k : Three R l m j') (m1 : Mobile Q e f i) (m2 : Mobile R l m j')
    (one : Plus Q e f x y z) (two : Plus R l m p q t') :
    Approx Q e f i R l m j' z t' := by
  obtain ⟨_,_,hx,hp,first⟩ := g
  obtain ⟨_,_,hy,hq,second⟩ := a
  refine ⟨_,_,add_end m1 hx hy one,add_end m2 hp hq two,?_⟩
  intro n j r nj nr
  obtain ⟨_,_,du,dv,c⟩ := first n j r nj nr
  obtain ⟨_,_,dw,dt,d⟩ := second n j r nj nr
  obtain ⟨_,ho⟩ := m1.tests.origin
  obtain ⟨_,hr⟩ := m2.tests.origin
  obtain ⟨_,sum⟩ := m1.panel.moves.sum_exists ho c.axis d.axis
  obtain ⟨_,other⟩ := m2.panel.moves.sum_exists hr c.flip.axis d.flip.axis
  exact ⟨_,_,⟨_,_,du,dw,sum⟩,⟨_,_,dv,dt,other⟩,c.plus h k d sum other⟩

theorem Approx.mul (g : Approx Q e f i R l m j' x p) (a : Approx Q e f i R l m j' y q)
    (h : Three Q e f i) (k : Three R l m j') (m1 : Mobile Q e f i) (m2 : Mobile R l m j')
    (one : Times Q e f x y z) (two : Times R l m p q t') :
    Approx Q e f i R l m j' z t' := by
  obtain ⟨_,_,hx,hp,first⟩ := id g
  obtain ⟨_,_,hy,hq,second⟩ := id a
  refine ⟨_,_,mul_end m1 hx hy (g.finite h k m1) (a.finite h k m1) one,
    mul_end m2 hp hq (g.flip.finite k h m2) (a.flip.finite k h m2) two,?_⟩
  intro n j r nj nr
  obtain ⟨_,_,du,dv,c⟩ := first n j r nj nr
  obtain ⟨_,_,dw,dt,d⟩ := second n j r nj nr
  obtain ⟨_,prod⟩ := m1.panel.moves.product_exists m1.panel.reflection m1.panel.projection
    c.axis d.axis
  obtain ⟨_,other⟩ := m2.panel.moves.product_exists m2.panel.reflection m2.panel.projection
    c.flip.axis d.flip.axis
  exact ⟨_,_,⟨_,_,du,dw,prod⟩,⟨_,_,dv,dt,other⟩,c.times h k d prod other⟩

theorem Approx.star (g : Approx Q e f i R l m j' x p)
    (h : Three Q e f i) (k : Three R l m j') (m1 : Mobile Q e f i) (m2 : Mobile R l m j')
    (one : Conjugate Q e f x z) (two : Conjugate R l m p t') :
    Approx Q e f i R l m j' z t' := by
  obtain ⟨_,_,hx,hp,common⟩ := g
  refine ⟨_,_,star_end m1 (identityRelabel Q) rfl hx one,
    star_end m2 (identityRelabel R) rfl hp two,?_⟩
  intro n j r nj nr
  obtain ⟨_,_,du,dv,c⟩ := common n j r nj nr
  obtain ⟨_,conj⟩ := m1.panel.moves.conjugate_exists m1.panel.reflection c.axis
  obtain ⟨_,other⟩ := m2.panel.moves.conjugate_exists m2.panel.reflection c.flip.axis
  exact ⟨_,_,⟨_,du,conj⟩,⟨_,dv,other⟩,c.star h k conj other⟩

#print axioms Approx.finite
#print axioms Approx.add
#print axioms Approx.mul
#print axioms Approx.star
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
