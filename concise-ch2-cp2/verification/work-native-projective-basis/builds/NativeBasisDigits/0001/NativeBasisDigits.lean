import NativeBasisBase

/-! Read the positive and negative digits of an integer expression
as two natural labels. Their difference is a literal label for the
original drawing. A positive output also has a predecessor index. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis
open NativeIncidencePlane (Origin Radial Numeral Plus Times Difference Opposite)
open PencilMoves (product_axis zero_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f i x y z a b c d u v w : X} {n m : Nat} {A B : Nat × Nat}

namespace Basic
variable (h : Basic Q e f i)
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

theorem read_natural (ha : Numeral Q e f n a) : PairReading Q e f (n,0) a := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨o,ho⟩ := r.origin
  exact ⟨a,o,ha,ho,p.commute ho (p.plus_zero (numeral_radial ha) ho)⟩

private theorem ungroup (ab : Plus Q e f a b u) (bc : Plus Q e f b c v)
    (av : Plus Q e f a v w) : Plus Q e f u c w := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  exact p.commute ho (p.regroup r s h.no_box (p.commute ho bc) (p.commute ho ab) (p.commute ho av))

theorem read_neg (gx : PairReading Q e f A x) (op : Opposite Q e f x y) :
    PairReading Q e f (A.2,A.1) y := by
  obtain ⟨a,b,ha,hb,add⟩ := gx
  obtain ⟨_,ho,g⟩ := op
  exact ⟨b,a,hb,ha,ungroup h add g (h.panel.moves.plus_zero (numeral_radial hb) ho)⟩

theorem read_add (gx : PairReading Q e f A x) (gy : PairReading Q e f B y) (sum : Plus Q e f x y z) :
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

theorem read_sub (gx : PairReading Q e f A x) (gy : PairReading Q e f B y)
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

theorem read_mul (gx : PairReading Q e f A x) (gy : PairReading Q e f B y)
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
  exact read_sub h (scale h ha gy ay) (scale h hb gy by') (p.right_dist r s h.no_box bx by' prod ay)

theorem read {t : IntegerTerm} (dx : IntegerTerm.Draw Q e f t x) :
    PairReading Q e f (integer_pair t) x := by
  induction t generalizing x with
  | nat n => exact read_natural h (n:=n) dx
  | lit j =>
    cases j with
    | ofNat n => exact read_natural h (n:=n) dx
    | negSucc n =>
      obtain ⟨u,du,op⟩ := dx
      exact read_neg h (read_natural h (n:=n.succ) du) op
  | one =>
    change x=e at dx
    subst x
    obtain ⟨_,p,r,_,_⟩ := h.ground
    obtain ⟨o,ho⟩ := r.origin
    exact read_natural h (n:=1) ⟨o,ho,p.commute ho (p.plus_zero (.inl rfl) ho)⟩
  | neg _ ih =>
    obtain ⟨_,du,op⟩ := dx
    exact read_neg h (ih du) op
  | add _ _ ih jh =>
    obtain ⟨_,du,_,dv,s⟩ := dx
    exact read_add h (ih du) (jh dv) s
  | sub _ _ ih jh =>
    obtain ⟨_,du,_,dv,d⟩ := dx
    exact read_sub h (ih du) (jh dv) d
  | mul _ _ ih jh =>
    obtain ⟨_,du,_,dv,p⟩ := dx
    exact read_mul h (ih du) (jh dv) p

#print axioms numeral_add
#print axioms numeral_mul
#print axioms read_natural
#print axioms read_neg
#print axioms read_add
#print axioms read_sub
#print axioms read_mul
#print axioms read
end Basic

def dropDigits (a b : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun t => t) (fun _ g t => g t.pred) b a

theorem drop_sum (a b : Nat) : dropDigits (a+b) a = b := by
  refine Nat.rec (motive := fun d => dropDigits (d+b) d = b) ?_ ?_ a
  · exact Nat.zero_add b
  · intro d ih
    rw [Nat.succ_add]
    exact ih

def literalOf (A : IntegerTerm) : Int :=
  let p := integer_pair A
  if p.2 ≤ p.1 then .ofNat (dropDigits p.1 p.2) else .negSucc (dropDigits p.2 p.1).pred

def indexOf (A : IntegerTerm) : Nat :=
  let p := integer_pair A
  (dropDigits p.1 p.2).pred

namespace Basic
variable (h : Basic Q e f i)
include h

theorem literal_of {A : IntegerTerm} (g : A.Draw Q e f x) :
    IntegerReading Q e f (literalOf A) x := by
  obtain ⟨u,v,hu,hv,sum⟩ := h.read g
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨o,ho⟩ := r.origin
  unfold literalOf
  let a := (integer_pair A).1
  let b := (integer_pair A).2
  change IntegerReading Q e f
    (if b ≤ a then .ofNat (dropDigits a b) else .negSucc (dropDigits b a).pred) x
  by_cases test : b ≤ a
  · obtain ⟨d,eq⟩ := Seed.Root.gap test
    rw [if_pos test,eq,drop_sum]
    obtain ⟨z,hz⟩ := h.number d
    obtain ⟨s,hs,t⟩ := h.numeral_add hv hz
    have same := (Axis.numeral_iff h.frame hu hs).mpr eq
    have tag := p.cancel ho (same ▸ sum) t
    exact tag.symm ▸ hz
  · obtain ⟨d,eq⟩ := Seed.Root.gap (Nat.succ_le_of_lt (Nat.lt_of_not_le test))
    have diff : b = a + d.succ := by rw [eq,Nat.succ_add,Nat.add_succ]
    rw [if_neg test,diff,drop_sum]
    obtain ⟨z,hz⟩ := h.number d.succ
    obtain ⟨s,hs,t⟩ := h.numeral_add hu hz
    have same := (Axis.numeral_iff h.frame hv hs).mpr diff
    have rx := ((p.vertical ho).mpr sum).axes.2.1
    obtain ⟨w,op⟩ := p.sum_exists ho (numeral_radial hz) rx
    have zero := p.cancel ho (p.regroup r pr h.no_box t op (same ▸ sum))
      (p.plus_zero (numeral_radial hu) ho)
    exact ⟨z,hz,w,zero.symm ▸ ho,op⟩

theorem index_of {A : IntegerTerm} (g : A.Draw Q e f x) (pos : PositiveMark Q e f x) :
    Numeral Q e f (indexOf A).succ x := by
  obtain ⟨n,num⟩ := pos
  obtain ⟨_,_,hu,hv,sum⟩ := h.read g
  obtain ⟨_,hs,t⟩ := h.numeral_add hv num
  obtain ⟨_,ho⟩ := h.panel.reflection.origin
  have eq := (Axis.numeral_iff h.frame hu hs).mp (h.panel.moves.single ho sum t)
  unfold indexOf
  change Numeral Q e f (dropDigits (integer_pair A).1 (integer_pair A).2).pred.succ x
  rw [eq,drop_sum]
  exact num

#print axioms dropDigits
#print axioms drop_sum
#print axioms literalOf
#print axioms indexOf
#print axioms literal_of
#print axioms index_of
end Basic
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis
