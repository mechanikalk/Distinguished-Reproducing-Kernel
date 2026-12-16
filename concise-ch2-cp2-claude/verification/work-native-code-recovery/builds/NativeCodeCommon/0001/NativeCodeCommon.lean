import NativeCodeCross

/-! A comparison derived for every pair of solutions. It is bijective
on finite radial drawings, even in the presence of poles in expressions. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
variable {X Y : Type} {Q : X → X → Prop} {R : Y → Y → Prop}
variable {e f i x y z w o u v : X} {a b c p q l : Y}

namespace Common
variable (h : Three Q e f i) (k : Three R a b c)
variable {r : Y} {t : GaussianTerm}

theorem axis (g : Common Q e f i R a b c x p) : Radial Q e x := by
  obtain ⟨_,dx,_⟩ := g
  exact dx.axis

include h in
theorem drawn (g : Common Q e f i R a b c x p) : Drawn Q e f i x := by
  obtain ⟨_,dx,_⟩ := g
  exact h.drawn_iff_gaussian.mpr dx.finite

include h k

theorem zero (ho : Origin Q x) (hp : Origin R p) : Common Q e f i R a b c x p :=
  ⟨_,Form.zero h ho,Form.zero k hp⟩

theorem unit : Common Q e f i R a b c e a :=
  ⟨_,Form.one h,Form.one k⟩

theorem imag : Common Q e f i R a b c i c :=
  ⟨_,Form.imaginary h,Form.imaginary k⟩

theorem plus (g : Common Q e f i R a b c x p) (l : Common Q e f i R a b c y q)
    (add : Plus Q e f x y z) (other : Plus R a b p q r) : Common Q e f i R a b c z r := by
  obtain ⟨_,sx,sp⟩ := g
  obtain ⟨_,ty,tq⟩ := l
  exact ⟨_,sx.add h ty add,sp.add k tq other⟩

theorem times (g : Common Q e f i R a b c x p) (l : Common Q e f i R a b c y q)
    (mul : Times Q e f x y z) (other : Times R a b p q r) : Common Q e f i R a b c z r := by
  obtain ⟨_,sx,sp⟩ := g
  obtain ⟨_,ty,tq⟩ := l
  exact ⟨_,sx.mul h ty mul,sp.mul k tq other⟩

theorem sum_image (g : Common Q e f i R a b c x p) (l : Common Q e f i R a b c y q)
    (d : Common Q e f i R a b c z r) (add : Plus Q e f x y z) : Plus R a b p q r := by
  obtain ⟨_,m,s,_,_⟩ := k.ground
  obtain ⟨_,ho⟩ := s.origin
  obtain ⟨_,other⟩ := m.sum_exists ho g.flip.axis l.flip.axis
  exact ((g.plus h k l add other).eq d h k).mp rfl ▸ other

theorem product_image (g : Common Q e f i R a b c x p) (l : Common Q e f i R a b c y q)
    (d : Common Q e f i R a b c z r) (mul : Times Q e f x y z) : Times R a b p q r := by
  obtain ⟨_,m,s,t,_⟩ := k.ground
  obtain ⟨_,other⟩ := m.product_exists s t g.flip.axis l.flip.axis
  exact ((g.times h k l mul other).eq d h k).mp rfl ▸ other

theorem origin (g : Common Q e f i R a b c x p) : Origin Q x ↔ Origin R p := by
  obtain ⟨_,ho⟩ := h.ground.2.reflection.origin
  obtain ⟨_,hp⟩ := k.ground.2.reflection.origin
  exact ⟨fun hx => (g.eq (zero h k hx hp) h k).mp rfl ▸ hp,
    fun op => (g.eq (zero h k ho op) h k).mpr rfl ▸ ho⟩

theorem draw (g : Common Q e f i R a b c x p) (dx : t.Draw Q e f i x) :
    t.Draw R a b c p := by
  induction t generalizing x p with
  | zero => exact (g.origin h k).mp dx
  | one => exact (g.eq (unit h k) h k).mp dx
  | imag => exact (g.eq (imag h k) h k).mp dx
  | neg _ ih =>
    obtain ⟨y,dy,o,ho,add⟩ := dx
    obtain ⟨_,l⟩ := total h k ⟨_,dy⟩
    obtain ⟨_,hp⟩ := k.ground.2.reflection.origin
    exact ⟨_,ih l dy,_,hp,l.sum_image h k g (zero h k ho hp) add⟩
  | add _ _ ih jh =>
    obtain ⟨_,du,_,dv,sum⟩ := dx
    obtain ⟨_,a⟩ := total h k ⟨_,du⟩
    obtain ⟨_,b⟩ := total h k ⟨_,dv⟩
    exact ⟨_,ih a du,_,jh b dv,a.sum_image h k b g sum⟩
  | mul _ _ ih jh =>
    obtain ⟨_,du,_,dv,mul⟩ := dx
    obtain ⟨_,a⟩ := total h k ⟨_,du⟩
    obtain ⟨_,b⟩ := total h k ⟨_,dv⟩
    exact ⟨_,ih a du,_,jh b dv,a.product_image h k b g mul⟩
  | inv _ ih =>
    obtain ⟨_,dy,inv⟩ := dx
    obtain ⟨_,l⟩ := total h k ⟨_,dy⟩
    exact ⟨_,ih l dy,l.product_image h k g (unit h k) inv⟩

theorem of_draw (dx : t.Draw Q e f i x) (dp : t.Draw R a b c p) :
    Common Q e f i R a b c x p := by
  obtain ⟨_,m⟩ := total h k ⟨_,dx⟩
  exact term_single k (m.draw h k dx) dp ▸ m

theorem draw_iff (g : Common Q e f i R a b c x p) (t : GaussianTerm) :
    t.Draw Q e f i x ↔ t.Draw R a b c p := ⟨g.draw h k,g.flip.draw k h⟩

#print axioms draw_iff
#print axioms of_draw
end Common
end Concise.NativeIncidenceDiagram.LocalBook.Profile
