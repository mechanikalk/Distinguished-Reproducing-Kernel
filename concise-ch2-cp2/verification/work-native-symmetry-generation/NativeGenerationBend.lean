import NativeGenerationShape

/-! A radial response commuting with changes of scale respects products.
Its central second differences scale linearly in the centre by incidence. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
open Seed Direction
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l : X}

variable {F G D : X → X → Prop} {h n : X}
open Projective (plus times)
variable (p : ReciprocalPanel Q e f i) (cF : Curve Q e F)
include p cF

theorem response (ax : F a x) (by' : F b y) (ab : Times Q e f a b d) (dz : F d z) :
    Times Q e f x y z := by
  obtain ⟨_,_,_,D,h,da,db⟩ := (p.times_iff _ _ _).mpr ab
  obtain ⟨_,l,g⟩ := cF.scales D h
  exact p.incidence.product p.movements l (g da cF.unit ax) (cF.axis by').2 (g db by' dz)

theorem label_unique (u : F x a) (v : F x b) : a=b := by
  have r := cF.axis u
  exact (p.moves.full_rays p.reflection p.projection).single
    (p.moves.one_times r.2) (response p cF cF.unit u (p.moves.one_times r.1) v)

theorem label_nonzero (u : F x a) (nz : ¬ Origin Q x) : ¬ Origin Q a := by
  obtain ⟨_,l,r,t⟩ := p.toPanel
  obtain ⟨_,ry,_,inv,_⟩ := l.right_inverse r t (cF.axis u).1 nz
  obtain ⟨_,v⟩ := cF.total _ ry
  exact (l.factors_nonzero r t (response p cF u v inv cF.unit) p.incidence.unit).1

omit cF in
theorem bend_fill (add : Plus Q e f x y u) (sub : Plus Q e f v y x)
    (fa : F u a) (fb : F v b) (fc : F x d)
    (out : Plus Q e f a b w) (dd : Plus Q e f d d n) :
    ∃ t, Bend Q e F x y t ∧ Plus Q e f n t w := by
  obtain ⟨_,ho⟩ := p.reflection.origin
  obtain ⟨_,s⟩ := p.moves.solve ho dd.1 out.1
  exact ⟨_,⟨_,_,_,_,_,_,_,(p.plus_iff _ _ _).mpr add,(p.plus_iff _ _ _).mpr sub,
    fa,fb,fc,(p.plus_iff _ _ _).mpr out,(p.plus_iff _ _ _).mpr dd,
    (p.plus_iff _ _ _).mpr s⟩,s⟩

theorem bend_total (rx : Radial Q e x) (ry : Radial Q e y) : ∃ z, Bend Q e F x y z := by
  obtain ⟨_,l,r,_⟩ := p.toPanel
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,add⟩ := l.sum_exists ho rx ry
  obtain ⟨v,sub⟩ := l.solve ho ry rx
  obtain ⟨_,fa⟩ := cF.total _ add.1
  obtain ⟨_,fb⟩ := cF.total v ((p.plus_iff _ _ _).mpr sub).2.1
  obtain ⟨_,fc⟩ := cF.total _ rx
  obtain ⟨_,out⟩ := l.sum_exists ho (cF.axis fa).2 (cF.axis fb).2
  obtain ⟨_,dd⟩ := l.sum_exists ho (cF.axis fc).2 (cF.axis fc).2
  obtain ⟨_,k,_⟩ := bend_fill p add (l.commute ho sub) fa fb fc out dd
  exact ⟨_,k⟩

omit p cF in
theorem bend_axes (k : Bend Q e F x y z) :
    Radial Q e x ∧ Radial Q e y ∧ Radial Q e z := by
  obtain ⟨_,_,_,_,_,_,_,a,_,_,_,_,_,_,b⟩ := k
  exact ⟨a.1,a.2.1,b.2.1⟩

theorem bend_linear (one : Bend Q e F e y u) (step : Bend Q e F x y v) :
    Times Q e f x u v := by
  obtain ⟨D,h,map⟩ := cF.linear y (bend_axes one).2.1
  exact p.drawing_comm (p.incidence.product p.movements h (map one) (bend_axes step).1 (map step))

theorem bend_unique (u : Bend Q e F x y a) (v : Bend Q e F x y b) : a=b := by
  obtain ⟨_,one⟩ := bend_total p cF (.inl rfl) (bend_axes u).2.1
  exact (p.moves.full_rays p.reflection p.projection).single
    (bend_linear p cF one u) (bend_linear p cF one v)

theorem bend_read (add : Plus Q e f x y u) (sub : Plus Q e f v y x)
    (fa : F u a) (fb : F v b) (fc : F x d)
    (out : Plus Q e f a b w) (dd : Plus Q e f d d n) (k : Bend Q e F x y t) :
    Plus Q e f n t w := by
  obtain ⟨_,h,s⟩ := bend_fill p add sub fa fb fc out dd
  exact bend_unique p cF h k ▸ s

omit cF in
theorem bend_even (neg : Opposite Q e f y z) (k : Bend Q e F x y t) :
    Bend Q e F x z t := by
  obtain ⟨_,l,_,_⟩ := p.toPanel
  obtain ⟨o,ho,add⟩ := neg
  obtain ⟨u,v,a,b,c,d,w,h,j,fa,fb,fc,ab,dd,s⟩ := k
  have step := (p.plus_iff _ _ _).mp h
  have back := (p.plus_iff _ _ _).mp j
  have forward : Plus Q e f x z v := Gap.ungroup p back add (l.plus_zero j.1 ho)
  have reversed : Plus Q e f u z x := Gap.ungroup p step add (l.plus_zero h.1 ho)
  exact ⟨v,u,b,a,c,d,w,(p.plus_iff _ _ _).mpr forward,(p.plus_iff _ _ _).mpr reversed,
    fb,fa,fc,(p.plus_iff _ _ _).mpr (l.commute ho ((p.plus_iff _ _ _).mp ab)),dd,s⟩

#print axioms response
#print axioms bend_total
#print axioms bend_linear
#print axioms bend_read
#print axioms bend_even
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
