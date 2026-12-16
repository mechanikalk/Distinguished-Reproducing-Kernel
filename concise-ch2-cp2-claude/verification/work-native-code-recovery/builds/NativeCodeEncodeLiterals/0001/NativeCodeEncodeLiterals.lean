import NativeProfileSolution

/-! Numerals and signed tokens are drawn with denominator one.
Each comparison uses the witnessed products of the integer terms.
Successor acts on drawings without evaluating any integer expression. -/
set_option genInjectivity false
set_option maxHeartbeats 2800000
set_option maxRecDepth 14000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Numeral Plus Times Opposite Inverse)
open PencilMoves (zero_axis)
variable {X : Type} {Q : X → X → Prop} {e f i x y z u v w a b d o : X}
variable {j k l m r s : Int} {n : Nat}

namespace CodeDraw
variable (h : Three Q e f i)
include h

theorem times_zero (hx : Radial Q e x) (ho : Origin Q o) : Times Q e f x o o :=
  let p := h.ground.2.moves
  ⟨x,e,p.on_axis hx ho,p.on_axis (.inl rfl) ho,hx⟩

theorem unit_number : Numeral Q e f 1 e := by
  obtain ⟨_,p,t,_,_⟩ := h.ground
  obtain ⟨o,ho⟩ := t.origin
  exact ⟨o,ho,p.commute ho (p.plus_zero (.inl rfl) ho)⟩

omit h in
theorem denominator {c : GaussianCode} (hd : Numeral Q e f c.den.succ d) :
    IntegerTerm.Draw Q e f (PointCode.den c) d := by
  obtain ⟨_,prev,add⟩ := hd
  exact ⟨_,prev,e,rfl,add⟩

theorem unit_den (j k : Int) : IntegerTerm.Draw Q e f (PointCode.den ⟨j,k,0⟩) e :=
  denominator (unit_number h)

/-- The computed numerators and denominator have the same three
drawings as the prescribed code. Reuse each cross product twice. -/
theorem test {c : GaussianCode} {A B D : IntegerTerm}
    (hx : IntegerReading Q e f c.re x) (hy : IntegerReading Q e f c.im y)
    (hd : Numeral Q e f c.den.succ d)
    (ha : IntegerTerm.Draw Q e f A x) (hb : IntegerTerm.Draw Q e f B y)
    (hn : IntegerTerm.Draw Q e f D d) : PointCode.Test Q e f c A B D := by
  obtain ⟨_,p,t,s,_⟩ := h.ground
  obtain ⟨_,xd⟩ := p.product_exists t s (h.signed_axis ⟨_,hx⟩) (numeral_radial hd)
  obtain ⟨_,yd⟩ := p.product_exists t s (h.signed_axis ⟨_,hy⟩) (numeral_radial hd)
  have den := denominator (c:=c) hd
  exact ⟨⟨_,⟨x,hx,d,hn,xd⟩,x,ha,d,den,xd⟩,⟨_,⟨y,hy,d,hn,yd⟩,y,hb,d,den,yd⟩⟩

theorem zero (ho : Origin Q o) : PointEncoded Q e f i ⟨0,0,0⟩ o :=
  ⟨.zero,test h ho ho (unit_number h) ho ho rfl,ho⟩

theorem one : PointEncoded Q e f i ⟨1,0,0⟩ e := by
  obtain ⟨_,ho⟩ := h.ground.2.reflection.origin
  exact ⟨.one,test h (unit_number h) ho (unit_number h) rfl ho rfl,rfl⟩

theorem imag : PointEncoded Q e f i ⟨0,1,0⟩ i := by
  obtain ⟨_,ho⟩ := h.ground.2.reflection.origin
  exact ⟨.imag,test h ho (unit_number h) (unit_number h) ho rfl rfl,rfl⟩

theorem add (hx : IntegerReading Q e f j x) (hy : IntegerReading Q e f k y)
    (hu : IntegerReading Q e f l u) (hv : IntegerReading Q e f m v)
    (ha : IntegerReading Q e f r a) (hb : IntegerReading Q e f s b)
    (sum : Plus Q e f x u a) (sum' : Plus Q e f y v b) :
    PointCode.Add Q e f ⟨j,k,0⟩ ⟨l,m,0⟩ ⟨r,s,0⟩ := by
  obtain ⟨_,p,t,_,_⟩ := h.ground
  have left := unit_den h j k
  have right := unit_den h l m
  have mul {j : Int} {x : X} (g : IntegerReading Q e f j x) :=
    p.times_one t (h.signed_axis ⟨j,g⟩)
  exact test h ha hb (unit_number h)
    ⟨x,⟨x,hx,e,right,mul hx⟩,u,⟨u,hu,e,left,mul hu⟩,sum⟩
    ⟨y,⟨y,hy,e,right,mul hy⟩,v,⟨v,hv,e,left,mul hv⟩,sum'⟩
    ⟨e,left,e,right,p.one_times (.inl rfl)⟩

theorem numeral (hx : Numeral Q e f n x) : PointEncoded Q e f i ⟨.ofNat n,0,0⟩ x := by
  refine Nat.rec (motive := fun m => ∀ {y}, Numeral Q e f m y →
    PointEncoded Q e f i ⟨.ofNat m,0,0⟩ y) (fun ho => zero h ho) ?_ n hx
  intro m ih y hy
  obtain ⟨_,p,t,_,_⟩ := h.ground
  obtain ⟨o,ho⟩ := t.origin
  obtain ⟨u,prev,step⟩ := id hy
  obtain ⟨A,code,draw⟩ := ih prev
  obtain ⟨B,unit,oneDraw⟩ := one h
  have testAdd : PointCode.Add Q e f ⟨.ofNat m,0,0⟩ ⟨1,0,0⟩ ⟨.ofNat m.succ,0,0⟩ :=
    add h prev ho (unit_number h) ho hy ho step (p.plus_zero (zero_axis ho) ho)
  exact ⟨.add A B,⟨_,_,code,unit,testAdd⟩,u,draw,e,oneDraw,step⟩

theorem signed (hx : IntegerReading Q e f j x) : PointEncoded Q e f i ⟨j,0,0⟩ x := by
  cases j with
  | ofNat n => exact numeral h hx
  | negSucc n =>
    obtain ⟨_,p,t,_,_⟩ := h.ground
    obtain ⟨o,ho⟩ := t.origin
    obtain ⟨u,hu,neg⟩ := id hx
    obtain ⟨A,code,draw⟩ := numeral h (n:=n.succ) hu
    have testNeg : PointCode.Neg Q e f ⟨.ofNat n.succ,0,0⟩ ⟨.negSucc n,0,0⟩ :=
      test h hx ho (unit_number h) ⟨u,hu,neg⟩
        ⟨o,ho,o,ho,p.plus_zero (zero_axis ho) ho⟩ (unit_den h _ _)
    exact ⟨.neg A,⟨_,code,testNeg⟩,u,draw,neg⟩

#print axioms times_zero
#print axioms unit_number
#print axioms denominator
#print axioms unit_den
#print axioms test
#print axioms zero
#print axioms one
#print axioms imag
#print axioms add
#print axioms numeral
#print axioms signed
end CodeDraw
end Concise.NativeIncidenceDiagram.LocalBook.Profile
