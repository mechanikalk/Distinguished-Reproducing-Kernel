import NativeProfileTables

/-! Every integer expression is drawn in both diagrams. The readings
are linked by a single table inclusion. Equality and strict order can
therefore be checked in either diagram without evaluating the syntax
in an external integer ring. -/
set_option genInjectivity false
set_option maxHeartbeats 3200000
set_option maxRecDepth 15000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Numeral Opposite Difference Plus Times)
open PencilMoves (zero_axis product_axis)
variable {X Y : Type} {Q : X → X → Prop} {R : Y → Y → Prop}
variable {e f i x y z : X} {a b c p q r : Y}

theorem int_exists (h : Three Q e f i) (u : IntegerTerm) :
    ∃ x, IntegerTerm.Draw Q e f u x ∧ Radial Q e x := by
  obtain ⟨_,m,s,t,_⟩ := h.ground
  obtain ⟨o,ho⟩ := s.origin
  have nat := Axis.number (Axis.from_pressure (pressure_iff.mpr h))
  have opp {x : X} (hx : Radial Q e x) : ∃ y, Opposite Q e f x y ∧ Radial Q e y := by
    obtain ⟨_,add⟩ := m.solve ho hx (zero_axis ho)
    exact ⟨_,⟨o,ho,add⟩,((m.vertical ho).mpr add).axes.2.1⟩
  induction u with
  | nat n =>
    obtain ⟨_,hx⟩ := nat n
    exact ⟨_,hx,numeral_radial hx⟩
  | lit j =>
    cases j with
    | ofNat n =>
      obtain ⟨_,hx⟩ := nat n
      exact ⟨_,hx,numeral_radial hx⟩
    | negSucc n =>
      obtain ⟨_,hx⟩ := nat n.succ
      obtain ⟨_,neg,hr⟩ := opp (numeral_radial hx)
      exact ⟨_,⟨_,hx,neg⟩,hr⟩
  | one => exact ⟨e,rfl,.inl rfl⟩
  | neg _ ih =>
    obtain ⟨_,hx,rx⟩ := ih
    obtain ⟨_,neg,hr⟩ := opp rx
    exact ⟨_,⟨_,hx,neg⟩,hr⟩
  | add _ _ ih jh =>
    obtain ⟨_,hx,rx⟩ := ih
    obtain ⟨_,hy,ry⟩ := jh
    obtain ⟨_,add⟩ := m.sum_exists ho rx ry
    exact ⟨_,⟨_,hx,_,hy,add⟩,add.1⟩
  | mul _ _ ih jh =>
    obtain ⟨_,hx,rx⟩ := ih
    obtain ⟨_,hy,ry⟩ := jh
    obtain ⟨_,mul⟩ := m.product_exists s t rx ry
    exact ⟨_,⟨_,hx,_,hy,mul⟩,product_axis mul⟩
  | sub _ _ ih jh =>
    obtain ⟨_,hx,rx⟩ := ih
    obtain ⟨_,hy,ry⟩ := jh
    obtain ⟨_,add⟩ := m.solve ho ry rx
    exact ⟨_,⟨_,hx,_,hy,add⟩,((m.vertical ho).mpr add).axes.2.1⟩

namespace Covers
variable (d : Covers Q e f i R a b c) (h : Three Q e f i) (k : Three R a b c)
include d h k

theorem link_add (gx : Link Q e f i R a b c x p) (gy : Link Q e f i R a b c y q)
    (add : Plus Q e f x y z) (other : Plus R a b p q r) : Link Q e f i R a b c z r := by
  obtain ⟨_,n,s,_,_⟩ := k.ground
  obtain ⟨_,ho⟩ := s.origin
  obtain ⟨_,gz⟩ := d.total h _ add.1
  exact n.single ho ((d.scalar h k).plus h k gx gy gz add) other ▸ gz

theorem link_neg (gx : Link Q e f i R a b c x p)
    (neg : Opposite Q e f x z) (other : Opposite R a b p r) : Link Q e f i R a b c z r := by
  obtain ⟨_,m,_,_,_⟩ := h.ground
  obtain ⟨_,n,_,_,_⟩ := k.ground
  obtain ⟨_,ho,add⟩ := neg
  obtain ⟨_,hj,plus⟩ := other
  obtain ⟨_,gz⟩ := d.total h _ ((m.vertical ho).mpr add).axes.2.1
  have go := d.draw (t:=.zero) h k ho hj
  exact n.cancel hj ((d.scalar h k).plus h k gx gz go add) plus ▸ gz

theorem link_nat {n : Nat} (hx : Numeral Q e f n x) (hp : Numeral R a b n p) :
    Link Q e f i R a b c x p := by
  refine Nat.rec (motive := fun l => ∀ {u v}, Numeral Q e f l u → Numeral R a b l v →
    Link Q e f i R a b c u v) ?_ ?_ n hx hp
  · exact fun hu hv => d.draw (t:=.zero) h k hu hv
  · intro _ ih _ _ hu hv
    obtain ⟨_,dx,add⟩ := hu
    obtain ⟨_,dp,other⟩ := hv
    exact d.link_add h k (ih dx dp) (d.scalar h k).unit add other

theorem int_link {u : IntegerTerm} (hx : IntegerTerm.Draw Q e f u x)
    (hp : IntegerTerm.Draw R a b u p) : Link Q e f i R a b c x p := by
  induction u generalizing x p with
  | nat n => exact d.link_nat h k (n:=n) hx hp
  | lit j =>
    cases j with
    | ofNat n => exact d.link_nat h k (n:=n) hx hp
    | negSucc n =>
      obtain ⟨_,dx,neg⟩ := hx
      obtain ⟨_,dp,other⟩ := hp
      exact d.link_neg h k (d.link_nat h k (n:=n.succ) dx dp) neg other
  | one => exact d.draw (t:=.one) h k hx hp
  | neg _ ih =>
    obtain ⟨_,dx,neg⟩ := hx
    obtain ⟨_,dp,other⟩ := hp
    exact d.link_neg h k (ih dx dp) neg other
  | add _ _ ih jh =>
    obtain ⟨_,dx,_,dy,add⟩ := hx
    obtain ⟨_,dp,_,dq,other⟩ := hp
    exact d.link_add h k (ih dx dp) (jh dy dq) add other
  | mul _ _ ih jh =>
    obtain ⟨_,n,s,t,_⟩ := k.ground
    obtain ⟨_,dx,_,dy,mul⟩ := hx
    obtain ⟨_,dp,_,dq,other⟩ := hp
    obtain ⟨_,gz⟩ := d.total h _ (product_axis mul)
    have prod := (d.scalar h k).times h k (ih dx dp) (jh dy dq) gz mul
    exact (n.full_rays s t).single prod other ▸ gz
  | sub _ _ ih jh =>
    obtain ⟨_,m,s,_,_⟩ := h.ground
    obtain ⟨_,n,t,_,_⟩ := k.ground
    obtain ⟨_,ho⟩ := s.origin
    obtain ⟨_,hj⟩ := t.origin
    obtain ⟨_,dx,_,dy,sub⟩ := hx
    obtain ⟨_,dp,_,dq,other⟩ := hp
    obtain ⟨_,gz⟩ := d.total h _ ((m.vertical ho).mpr sub).axes.2.1
    have sum := (d.scalar h k).plus h k (jh dy dq) gz (ih dx dp) sub
    exact n.cancel hj sum other ▸ gz

theorem int_equal (u v : IntegerTerm) :
    IntegerTerm.Equal Q e f u v ↔ IntegerTerm.Equal R a b u v := by
  constructor
  · rintro ⟨_,du,dv⟩
    obtain ⟨_,pu,_⟩ := int_exists k u
    obtain ⟨_,pv,_⟩ := int_exists k v
    exact ⟨_,(d.int_link h k du pu).unique k (d.int_link h k dv pv) ▸ pu,pv⟩
  · rintro ⟨_,pu,pv⟩
    obtain ⟨_,du,_⟩ := int_exists h u
    obtain ⟨_,dv,_⟩ := int_exists h v
    exact ⟨_,(d.int_link h k du pu).flip.unique h (d.int_link h k dv pv).flip ▸ du,dv⟩

omit d h k in
private theorem less_iff (Q : X → X → Prop) (e f : X) (u v : IntegerTerm) :
    IntegerTerm.Less Q e f u v ↔ ∃ n : Nat, IntegerTerm.Equal Q e f (.add u (.nat n.succ)) v := by
  constructor
  · rintro ⟨x,dx,y,dy,n,z,hz,add⟩
    exact ⟨n,y,⟨x,dx,z,hz,add⟩,dy⟩
  · rintro ⟨n,y,⟨x,dx,z,hz,add⟩,dy⟩
    exact ⟨x,dx,y,dy,n,z,hz,add⟩

theorem int_less (u v : IntegerTerm) :
    IntegerTerm.Less Q e f u v ↔ IntegerTerm.Less R a b u v :=
  (less_iff Q e f u v).trans ((exists_congr fun _ => d.int_equal h k _ _).trans
    (less_iff R a b u v).symm)

omit d h k in
private theorem le_iff (Q : X → X → Prop) (e f : X) (n m : Nat) :
    PointNatLE Q e f n m ↔ IntegerTerm.Equal Q e f (.nat n) (.nat m) ∨
      IntegerTerm.Less Q e f (.nat n) (.nat m) := by
  constructor
  · rintro ⟨x,dx,y,dy,eq|lt⟩
    · exact .inl ⟨y,eq ▸ dx,dy⟩
    · exact .inr ⟨x,dx,y,dy,lt⟩
  · rintro (⟨x,dx,dy⟩|⟨x,dx,y,dy,lt⟩)
    · exact ⟨x,dx,x,dy,.inl rfl⟩
    · exact ⟨x,dx,y,dy,.inr lt⟩

theorem nat_le (n m : Nat) : PointNatLE Q e f n m ↔ PointNatLE R a b n m :=
  (le_iff Q e f n m).trans ((or_congr (d.int_equal h k _ _) (d.int_less h k _ _)).trans
    (le_iff R a b n m).symm)

#print axioms int_exists
#print axioms link_add
#print axioms link_neg
#print axioms link_nat
#print axioms int_link
#print axioms int_equal
#print axioms less_iff
#print axioms int_less
#print axioms le_iff
#print axioms nat_le
end Covers
end Concise.NativeIncidenceDiagram.LocalBook.Profile
