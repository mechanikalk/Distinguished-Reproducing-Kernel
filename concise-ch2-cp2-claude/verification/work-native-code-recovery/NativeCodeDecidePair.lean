import NativeCodeOrder

/-! An executable pair of natural indices represents a signed drawing.
The two parts are interpreted by the relation negative + value = positive.
The product rule scales the second drawing twice and takes the difference.
There is no passage through a ring interpretation of the point diagram. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Numeral Plus Times Opposite Difference)
open PencilMoves (product_axis zero_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f i x y z a b c d u v w : X} {n m : Nat} {A B : Nat × Nat}

def integer_pair : IntegerTerm → Nat × Nat
  | .lit (.ofNat n) => (n,0)
  | .lit (.negSucc n) => (0,n.succ)
  | .nat n => (n,0)
  | .one => (1,0)
  | .neg s => let p := integer_pair s; (p.2,p.1)
  | .add s t =>
    let p := integer_pair s
    let q := integer_pair t
    (p.1 + q.1,p.2 + q.2)
  | .sub s t =>
    let p := integer_pair s
    let q := integer_pair t
    (p.1 + q.2,p.2 + q.1)
  | .mul s t =>
    let p := integer_pair s
    let q := integer_pair t
    (p.1 * q.1 + p.2 * q.2,p.1 * q.2 + p.2 * q.1)

def PairReading (Q : X → X → Prop) (e f : X) (A : Nat × Nat) (x : X) :=
  ∃ u v, Numeral Q e f A.1 u ∧ Numeral Q e f A.2 v ∧ Plus Q e f v x u

namespace PairReading
variable (h : Three Q e f i)
include h

theorem numeral_add (ha : Numeral Q e f n a) (hb : Numeral Q e f m b) :
    ∃ c, Numeral Q e f (n+m) c ∧ Plus Q e f a b c := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  refine Nat.rec (motive := fun j => ∀ {b}, Numeral Q e f j b →
    ∃ c, Numeral Q e f (n+j) c ∧ Plus Q e f a b c) ?_ ?_ m hb
  · exact fun hz => ⟨a,ha,p.plus_zero (numeral_radial ha) hz⟩
  · intro j ih _ hu
    obtain ⟨_,hv,step⟩ := hu
    obtain ⟨w,hw,add⟩ := ih hv
    obtain ⟨c,inc⟩ := p.sum_exists ho add.1 (.inl rfl)
    exact ⟨c,⟨w,hw,inc⟩,p.transport ho add step inc⟩

theorem numeral_mul (ha : Numeral Q e f n a) (hb : Numeral Q e f m b) :
    ∃ c, Numeral Q e f (n*m) c ∧ Times Q e f a b c := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  have ra := numeral_radial ha
  refine Nat.rec (motive := fun j => ∀ {b}, Numeral Q e f j b →
    ∃ c, Numeral Q e f (n*j) c ∧ Times Q e f a b c) ?_ ?_ m hb
  · intro b hz
    exact ⟨b,hz,_,_,p.on_axis ra hz,p.on_axis (.inl rfl) hz,ra⟩
  · intro j ih b hu
    obtain ⟨_,hv,step⟩ := hu
    obtain ⟨w,hw,mul⟩ := ih hv
    obtain ⟨c,hc,add⟩ := numeral_add h hw ha
    obtain ⟨_,prod⟩ := p.product_exists r s ra step.1
    exact ⟨c,hc,p.single ho (p.left_dist r s h.no_box step mul (p.times_one r ra) prod) add ▸ prod⟩

theorem natural (ha : Numeral Q e f n a) : PairReading Q e f (n,0) a := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨o,ho⟩ := r.origin
  exact ⟨a,o,ha,ho,p.commute ho (p.plus_zero (numeral_radial ha) ho)⟩

private theorem ungroup (ab : Plus Q e f a b u) (bc : Plus Q e f b c v)
    (av : Plus Q e f a v w) : Plus Q e f u c w := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  exact p.commute ho (p.regroup r s h.no_box (p.commute ho bc) (p.commute ho ab) (p.commute ho av))

theorem neg (gx : PairReading Q e f A x) (op : Opposite Q e f x y) :
    PairReading Q e f (A.2,A.1) y := by
  obtain ⟨a,b,ha,hb,add⟩ := gx
  obtain ⟨_,ho,g⟩ := op
  exact ⟨b,a,hb,ha,ungroup h add g (h.ground.2.moves.plus_zero (numeral_radial hb) ho)⟩

theorem add (gx : PairReading Q e f A x) (gy : PairReading Q e f B y) (sum : Plus Q e f x y z) :
    PairReading Q e f (A.1+B.1,A.2+B.2) z := by
  obtain ⟨a,b,ha,hb,bx⟩ := gx
  obtain ⟨c,d,hc,hd,dy⟩ := gy
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨u,hu,ac⟩ := numeral_add h ha hc
  obtain ⟨v,hv,bd⟩ := numeral_add h hb hd
  obtain ⟨_,xc⟩ := p.sum_exists ho ((p.vertical ho).mpr sum).axes.1 (numeral_radial hc)
  have dz := p.regroup r s h.no_box dy (p.commute ho sum) (p.commute ho xc)
  exact ⟨u,v,hu,hv,ungroup h bd dz (p.regroup r s h.no_box bx xc ac)⟩

theorem sub (gx : PairReading Q e f A x) (gy : PairReading Q e f B y)
    (diff : Difference Q e f x y z) : PairReading Q e f (A.1+B.2,A.2+B.1) z := by
  obtain ⟨a,b,ha,hb,bx⟩ := gx
  obtain ⟨c,d,hc,hd,dy⟩ := gy
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨u,hu,ad⟩ := numeral_add h ha hd
  obtain ⟨v,hv,bc⟩ := numeral_add h hb hc
  obtain ⟨_,dx⟩ := p.sum_exists ho (numeral_radial hd) diff.1
  have cz := ungroup h dy diff dx
  exact ⟨u,v,hu,hv,ungroup h bc cz (p.regroup r s h.no_box bx (p.commute ho dx) ad)⟩

private theorem scale (ha : Numeral Q e f n a) (gy : PairReading Q e f B y)
    (prod : Times Q e f a y z) : PairReading Q e f (n*B.1,n*B.2) z := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨c,d,hc,hd,dy⟩ := gy
  obtain ⟨u,hu,ac⟩ := numeral_mul h ha hc
  obtain ⟨v,hv,ad⟩ := numeral_mul h ha hd
  exact ⟨u,v,hu,hv,p.left_dist r s h.no_box dy ad prod ac⟩

theorem mul (gx : PairReading Q e f A x) (gy : PairReading Q e f B y)
    (prod : Times Q e f x y z) :
    PairReading Q e f (A.1*B.1+A.2*B.2,A.1*B.2+A.2*B.1) z := by
  obtain ⟨a,b,ha,hb,bx⟩ := gx
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  have ry : Radial Q e y := by
    obtain ⟨_,_,_,_,plus⟩ := gy
    exact ((p.vertical ho).mpr plus).axes.2.1
  obtain ⟨_,ay⟩ := p.product_exists r s (numeral_radial ha) ry
  obtain ⟨_,by'⟩ := p.product_exists r s (numeral_radial hb) ry
  exact sub h (scale h ha gy ay) (scale h hb gy by') (p.right_dist r s h.no_box bx by' prod ay)

theorem read {t : IntegerTerm} (dx : IntegerTerm.Draw Q e f t x) :
    PairReading Q e f (integer_pair t) x := by
  induction t generalizing x with
  | nat n => exact natural h (n:=n) dx
  | lit j =>
    cases j with
    | ofNat n => exact natural h (n:=n) dx
    | negSucc n =>
      obtain ⟨u,du,op⟩ := dx
      exact neg h (natural h (n:=n.succ) du) op
  | one =>
    change x=e at dx
    subst x
    obtain ⟨_,p,r,_,_⟩ := h.ground
    obtain ⟨o,ho⟩ := r.origin
    exact natural h (n:=1) ⟨o,ho,p.commute ho (p.plus_zero (.inl rfl) ho)⟩
  | neg _ ih =>
    obtain ⟨_,du,op⟩ := dx
    exact neg h (ih du) op
  | add _ _ ih jh =>
    obtain ⟨_,du,_,dv,s⟩ := dx
    exact add h (ih du) (jh dv) s
  | sub _ _ ih jh =>
    obtain ⟨_,du,_,dv,d⟩ := dx
    exact sub h (ih du) (jh dv) d
  | mul _ _ ih jh =>
    obtain ⟨_,du,_,dv,p⟩ := dx
    exact mul h (ih du) (jh dv) p

#print axioms numeral_add
#print axioms numeral_mul
#print axioms natural
#print axioms neg
#print axioms add
#print axioms sub
#print axioms mul
#print axioms read
end PairReading
end Concise.NativeIncidenceDiagram.LocalBook.Profile
