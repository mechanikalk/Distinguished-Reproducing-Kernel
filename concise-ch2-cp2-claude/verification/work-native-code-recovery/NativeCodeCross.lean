import NativeCodeOrder
import NativeCodePolynomial

/-! Equality of any two displayed fractions is decided by comparing the
two cross products on the integer pencil. The same test reads equality
of both coefficients of complex drawings. -/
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

theorem unique_int (h : Three Q e f i) {d : IntegerTerm}
    (g : d.Draw Q e f x) (l : d.Draw Q e f y) : x=y :=
  SignedMatch.unique h h (int_match h h g g) (int_match h h g l)

def Part.Equal (s t : Part) (Q : X → X → Prop) (e f : X) :=
  IntegerTerm.Equal Q e f (.mul t.bot s.top) (.mul s.bot t.top)

theorem Part.test (h : Three Q e f i) {s t : Part} (g : s.At Q e f x)
    (l : t.At Q e f y) : x=y ↔ Part.Equal s t Q e f := by
  obtain ⟨_,m,r,d,_⟩ := h.ground
  have rx := h.real_axis g.real
  have ry := h.real_axis l.real
  obtain ⟨A,U,da,du,a,_,ax⟩ := g
  obtain ⟨B,V,db,dv,b,_,by'⟩ := l
  obtain ⟨C,ab⟩ := m.product_exists r d a.axis b.axis
  obtain ⟨T,bu⟩ := m.product_exists r d b.axis (product_axis ax)
  obtain ⟨W,av⟩ := m.product_exists r d a.axis (product_axis by')
  obtain ⟨_,cx⟩ := m.product_exists r d (product_axis ab) rx
  obtain ⟨_,cy⟩ := m.product_exists r d (product_axis ab) ry
  have ct := m.mul_assoc r d h.no_box (h.drawing_comm ab) ax cx bu ▸ cx
  have cw := m.mul_assoc r d h.no_box ab by' cy av ▸ cy
  have dt : IntegerTerm.Draw Q e f (.mul t.bot s.top) T := ⟨B,db,U,du,bu⟩
  have dw : IntegerTerm.Draw Q e f (.mul s.bot t.top) W := ⟨A,da,V,dv,av⟩
  constructor
  · rintro rfl
    exact ⟨_,(m.full_rays r d).single ct cw ▸ dt,dw⟩
  · rintro ⟨_,dt',dw'⟩
    obtain rfl := unique_int h dt dt'
    obtain rfl := unique_int h dw dw'
    exact cancel_factor (m.full_rays r d) (h.mark_nonzero (h.mark_product a b ab)) ct cw

def Form.Equal (s t : Form) (Q : X → X → Prop) (e f : X) :=
  s.re.Equal t.re Q e f ∧ s.im.Equal t.im Q e f

theorem Form.test (h : Three Q e f i) {s t : Form} (g : s.At Q e f i x)
    (l : t.At Q e f i y) : x=y ↔ Form.Equal s t Q e f := by
  obtain ⟨_,m,r,d,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,_,_,ra,rb,ic,add⟩ := g
  obtain ⟨_,_,_,ru,rv,id',other⟩ := l
  refine Iff.trans ?_ (and_congr (Part.test h ra ru) (Part.test h rb rv))
  constructor
  · rintro rfl
    exact h.gaussian_unique ra.real rb.real ic add ru.real rv.real id' other
  · rintro ⟨rfl,rfl⟩
    obtain rfl := (m.full_rays r d).single ic id'
    exact m.single ho add other

theorem Form.transfer (h : Three Q e f i) (k : Three R a b c) (s t : Form) :
    Form.Equal s t Q e f ↔ Form.Equal s t R a b :=
  and_congr (int_equal_iff h k _ _) (int_equal_iff h k _ _)

def Common (Q : X → X → Prop) (e f i : X) (R : Y → Y → Prop)
    (a b c : Y) (x : X) (p : Y) :=
  ∃ s : Form, s.At Q e f i x ∧ s.At R a b c p

theorem Common.flip (g : Common Q e f i R a b c x p) : Common R a b c Q e f i p x :=
  g.imp fun _ pair => pair.symm

theorem Common.eq (g : Common Q e f i R a b c x p) (l : Common Q e f i R a b c y q)
    (h : Three Q e f i) (k : Three R a b c) : x=y ↔ p=q := by
  obtain ⟨s,m,n⟩ := g
  obtain ⟨t,u,v⟩ := l
  exact (Form.test h m u).trans ((Form.transfer h k s t).trans (Form.test k n v).symm)

theorem Common.total (h : Three Q e f i) (k : Three R a b c) (g : Drawn Q e f i x) :
    ∃ p, Common Q e f i R a b c x p := by
  obtain ⟨_,m,r,pr,_⟩ := k.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,_,_,ra,rb,ic,add⟩ := h.finite_gaussian g
  obtain ⟨s,rs,_,ps⟩ := Part.share k ra
  obtain ⟨t,rt,_,pt⟩ := Part.share k rb
  obtain ⟨_,mul⟩ := m.product_exists r pr (term_axis k (t:=.imag) rfl) (k.real_axis pt.real)
  obtain ⟨_,sum⟩ := m.sum_exists ho (k.real_axis ps.real) (product_axis mul)
  exact ⟨_,⟨s,t⟩,⟨_,_,_,rs,rt,ic,add⟩,_,_,_,ps,pt,mul,sum⟩

#print axioms Form.test
#print axioms Common.eq
#print axioms Common.total
end Concise.NativeIncidenceDiagram.LocalBook.Profile
