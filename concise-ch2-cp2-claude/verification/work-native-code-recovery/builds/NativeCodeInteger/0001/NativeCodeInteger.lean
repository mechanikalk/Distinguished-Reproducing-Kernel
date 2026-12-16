import NativeProfileSolution

/-! A signed reading shared by two diagrams. The tag is syntax only.
A successor extends a natural reading or cancels one step of a negative
reading. Addition and multiplication then follow by simultaneous walks.
No comparison map between the diagrams is assumed. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Numeral Plus Times Opposite Difference)
open PencilMoves (zero_axis)
variable {X Y : Type} {Q : X → X → Prop} {R : Y → Y → Prop}
variable {e f i x y z : X} {a b c p q r : Y} {n : Nat}

def SignedMatch (Q : X → X → Prop) (e f : X) (R : Y → Y → Prop) (a b : Y)
    (x : X) (p : Y) :=
  ∃ j, IntegerReading Q e f j x ∧ IntegerReading R a b j p

namespace SignedMatch

theorem flip (g : SignedMatch Q e f R a b x p) : SignedMatch R a b Q e f p x := by
  obtain ⟨j,t,u⟩ := g
  exact ⟨j,u,t⟩

theorem radial (g : SignedMatch Q e f R a b x p) (h : Three Q e f i) : Radial Q e x := by
  obtain ⟨j,t,_⟩ := g
  exact h.signed_axis ⟨j,t⟩

theorem natural (u : Numeral Q e f n x) (v : Numeral R a b n p) :
    SignedMatch Q e f R a b x p := ⟨.ofNat n,u,v⟩

private theorem undo (h : Three Q e f i) (g : Opposite Q e f x y)
    (j : Opposite Q e f y z) : x=z := by
  obtain ⟨_,ho,s⟩ := g
  obtain ⟨_,hu,t⟩ := j
  have m := h.ground.2.moves
  exact m.cancel ho (m.commute ho s) (m.zero_unique hu ho ▸ t)

private theorem neg_zero (h : Three Q e f i) (hx : Origin Q x)
    (g : Opposite Q e f x y) : Origin Q y := by
  obtain ⟨_,ho,s⟩ := g
  have m := h.ground.2.moves
  exact m.cancel ho (m.zero_unique hx ho ▸ m.plus_zero (zero_axis hx) hx) s ▸ hx

private theorem pos_opp (h : Three Q e f i) (k : Three R a b c)
    (u : Numeral Q e f n x) (v : Numeral R a b n p)
    (g : Opposite Q e f x y) (j : Opposite R a b p q) :
    SignedMatch Q e f R a b y q := by
  refine Nat.casesOn (motive := fun t => Numeral Q e f t x → Numeral R a b t p →
    SignedMatch Q e f R a b y q) n ?_ ?_ u v
  · exact fun hx hp => natural (n:=0) (neg_zero h hx g) (neg_zero k hp j)
  · exact fun t hx hp => ⟨.negSucc t,⟨x,hx,g⟩,⟨p,hp,j⟩⟩

theorem neg (h : Three Q e f i) (k : Three R a b c)
    (gx : SignedMatch Q e f R a b x p)
    (g : Opposite Q e f x y) (j : Opposite R a b p q) :
    SignedMatch Q e f R a b y q := by
  obtain ⟨l,hx,hp⟩ := gx
  cases l with
  | ofNat n => exact pos_opp h k (n:=n) hx hp g j
  | negSucc n =>
    obtain ⟨_,du,ou⟩ := hx
    obtain ⟨_,dv,ov⟩ := hp
    exact natural (undo h ou g ▸ du) (undo k ov j ▸ dv)

theorem zero (h : Three Q e f i) (k : Three R a b c)
    (gx : SignedMatch Q e f R a b x p) (ho : Origin Q x) : Origin R p := by
  obtain ⟨l,hx,hp⟩ := gx
  cases l with
  | ofNat n =>
    refine Nat.casesOn (motive := fun t => Numeral Q e f t x → Numeral R a b t p →
      Origin R p) n (fun _ hg => hg) ?_ hx hp
    exact fun t hu _ => False.elim (h.mark_nonzero ⟨t,hu⟩ ho)
  | negSucc n =>
    obtain ⟨_,du,_,hz,op⟩ := hx
    exact False.elim (h.mark_nonzero ⟨n,du⟩
      (neg_zero h ho ⟨_,hz,h.ground.2.moves.commute hz op⟩))

private theorem shorten (h : Three Q e f i) (d : IntegerReading Q e f (.negSucc n) x)
    (s : Plus Q e f x e y) : ∃ w, Numeral Q e f n w ∧ Opposite Q e f w y := by
  obtain ⟨_,⟨w,u,t⟩,o,ho,g⟩ := d
  obtain ⟨_,m,l,j,_⟩ := h.ground
  exact ⟨w,u,o,ho,m.regroup l j h.no_box t (m.commute ho s) g⟩

theorem step (h : Three Q e f i) (k : Three R a b c)
    (gx : SignedMatch Q e f R a b x p) (s : Plus Q e f x e y)
    (t : Plus R a b p a q) : SignedMatch Q e f R a b y q := by
  obtain ⟨l,hx,hp⟩ := gx
  cases l with
  | ofNat n => exact natural (n:=n.succ) ⟨x,hx,s⟩ ⟨p,hp,t⟩
  | negSucc n =>
    obtain ⟨_,du,ou⟩ := shorten h (n:=n) hx s
    obtain ⟨_,dv,ov⟩ := shorten k (n:=n) hp t
    exact pos_opp h k du dv ou ov

private theorem prev_sum (h : Three Q e f i) (hx : Radial Q e x)
    (u : Numeral Q e f n.succ y) (s : Plus Q e f x y z) :
    ∃ l j, Numeral Q e f n l ∧ Plus Q e f x l j ∧ Plus Q e f j e z := by
  obtain ⟨_,m,w,_,_⟩ := h.ground
  obtain ⟨_,ho⟩ := w.origin
  obtain ⟨l,dl,t⟩ := u
  obtain ⟨j,add⟩ := m.sum_exists ho hx (numeral_radial dl)
  obtain ⟨_,inc⟩ := m.sum_exists ho add.1 (.inl rfl)
  exact ⟨l,j,dl,add,m.single ho (m.transport ho add t inc) s ▸ inc⟩

private theorem add_nat (h : Three Q e f i) (k : Three R a b c)
    (gx : SignedMatch Q e f R a b x p) (u : Numeral Q e f n y) (v : Numeral R a b n q)
    (s : Plus Q e f x y z) (t : Plus R a b p q r) : SignedMatch Q e f R a b z r := by
  have hx := gx.radial h
  have hp := gx.flip.radial k
  refine Nat.rec (motive := fun j => ∀ {y q z r}, Numeral Q e f j y → Numeral R a b j q →
    Plus Q e f x y z → Plus R a b p q r → SignedMatch Q e f R a b z r) ?_ ?_ n u v s t
  · intro _ _ _ _ hu hv g j
    have l := h.ground.2.moves
    have m := k.ground.2.moves
    exact l.single hu (l.plus_zero hx hu) g ▸ m.single hv (m.plus_zero hp hv) j ▸ gx
  · intro n ih _ _ _ _ hu hv g j
    obtain ⟨_,_,du,au,su⟩ := prev_sum h hx hu g
    obtain ⟨_,_,dv,av,sv⟩ := prev_sum k hp hv j
    exact step h k (ih du dv au av) su sv

private theorem reflect_sum (h : Three Q e f i) (hx : Radial Q e x)
    (u : Numeral Q e f n y) (op : Opposite Q e f y z)
    {w : X} (s : Plus Q e f x z w) :
    ∃ l j, Opposite Q e f x l ∧ Plus Q e f l y j ∧ Opposite Q e f j w := by
  obtain ⟨_,m,t,d,_⟩ := h.ground
  obtain ⟨o,ho⟩ := t.origin
  obtain ⟨l,neg⟩ := m.solve ho hx (zero_axis ho)
  obtain ⟨j,add⟩ := m.sum_exists ho ((m.vertical ho).mpr neg).axes.2.1 (numeral_radial u)
  exact ⟨l,j,⟨o,ho,neg⟩,add,m.opposite_sum t d h.no_box add s ⟨o,ho,m.commute ho neg⟩ op⟩

theorem add (h : Three Q e f i) (k : Three R a b c)
    (gx : SignedMatch Q e f R a b x p) (gy : SignedMatch Q e f R a b y q)
    (s : Plus Q e f x y z) (t : Plus R a b p q r) : SignedMatch Q e f R a b z r := by
  obtain ⟨l,hy,hq⟩ := gy
  cases l with
  | ofNat n => exact add_nat h k gx (n:=n) hy hq s t
  | negSucc n =>
    obtain ⟨_,du,ou⟩ := hy
    obtain ⟨_,dv,ov⟩ := hq
    obtain ⟨_,_,nu,au,su⟩ := reflect_sum h (gx.radial h) du ou s
    obtain ⟨_,_,nv,av,sv⟩ := reflect_sum k (gx.flip.radial k) dv ov t
    exact neg h k (add_nat h k (neg h k gx nu nv) du dv au av) su sv

private theorem as_sum (h : Three Q e f i) (hy : Radial Q e y)
    (d : Difference Q e f x y z) : ∃ l, Opposite Q e f y l ∧ Plus Q e f x l z := by
  obtain ⟨_,m,t,u,_⟩ := h.ground
  obtain ⟨o,ho⟩ := t.origin
  obtain ⟨l,op⟩ := m.solve ho hy (zero_axis ho)
  have rz := ((m.vertical ho).mpr d).axes.2.1
  obtain ⟨_,sum⟩ := m.sum_exists ho d.1 ((m.vertical ho).mpr op).axes.2.1
  exact ⟨l,⟨o,ho,op⟩,m.add_assoc t u h.no_box (m.commute ho d) op sum
    (m.plus_zero rz ho) ▸ sum⟩

theorem sub (h : Three Q e f i) (k : Three R a b c)
    (gx : SignedMatch Q e f R a b x p) (gy : SignedMatch Q e f R a b y q)
    (s : Difference Q e f x y z) (t : Difference R a b p q r) :
    SignedMatch Q e f R a b z r := by
  obtain ⟨_,ou,au⟩ := as_sum h (gy.radial h) s
  obtain ⟨_,ov,av⟩ := as_sum k (gy.flip.radial k) t
  exact add h k gx (neg h k gy ou ov) au av

private theorem zero_mul (h : Three Q e f i) (hx : Radial Q e x)
    (hy : Origin Q y) : Times Q e f x y y := by
  have m := h.ground.2.moves
  exact ⟨_,_,m.on_axis hx hy,m.on_axis (.inl rfl) hy,hx⟩

private theorem prev_mul (h : Three Q e f i) (hx : Radial Q e x)
    (u : Numeral Q e f n.succ y) (s : Times Q e f x y z) :
    ∃ l j, Numeral Q e f n l ∧ Times Q e f x l j ∧ Plus Q e f j x z := by
  obtain ⟨_,m,w,d,_⟩ := h.ground
  obtain ⟨l,dl,t⟩ := u
  obtain ⟨j,mul⟩ := m.product_exists w d hx (numeral_radial dl)
  exact ⟨l,j,dl,mul,m.left_dist w d h.no_box t mul (m.times_one w hx) s⟩

private theorem mul_nat (h : Three Q e f i) (k : Three R a b c)
    (gx : SignedMatch Q e f R a b x p) (u : Numeral Q e f n y) (v : Numeral R a b n q)
    (s : Times Q e f x y z) (t : Times R a b p q r) : SignedMatch Q e f R a b z r := by
  have hx := gx.radial h
  have hp := gx.flip.radial k
  refine Nat.rec (motive := fun j => ∀ {y q z r}, Numeral Q e f j y → Numeral R a b j q →
    Times Q e f x y z → Times R a b p q r → SignedMatch Q e f R a b z r) ?_ ?_ n u v s t
  · intro _ _ _ _ hu hv g j
    obtain ⟨_,l,u₁,u₂,_⟩ := h.ground
    obtain ⟨_,m,v₁,v₂,_⟩ := k.ground
    exact natural (n:=0) ((l.full_rays u₁ u₂).single (zero_mul h hx hu) g ▸ hu)
      ((m.full_rays v₁ v₂).single (zero_mul k hp hv) j ▸ hv)
  · intro n ih _ _ _ _ hu hv g j
    obtain ⟨_,_,du,mu,su⟩ := prev_mul h hx hu g
    obtain ⟨_,_,dv,mv,sv⟩ := prev_mul k hp hv j
    exact add h k (ih du dv mu mv) gx su sv

private theorem reflect_mul (h : Three Q e f i) (hx : Radial Q e x)
    (u : Numeral Q e f n y) (op : Opposite Q e f y z)
    {w : X} (s : Times Q e f x z w) :
    ∃ l, Times Q e f x y l ∧ Opposite Q e f l w := by
  obtain ⟨_,m,t,d,_⟩ := h.ground
  obtain ⟨o,ho,g⟩ := op
  obtain ⟨l,mul⟩ := m.product_exists t d hx (numeral_radial u)
  exact ⟨l,mul,o,ho,m.left_dist t d h.no_box g mul s (zero_mul h hx ho)⟩

theorem mul (h : Three Q e f i) (k : Three R a b c)
    (gx : SignedMatch Q e f R a b x p) (gy : SignedMatch Q e f R a b y q)
    (s : Times Q e f x y z) (t : Times R a b p q r) : SignedMatch Q e f R a b z r := by
  obtain ⟨l,hy,hq⟩ := gy
  cases l with
  | ofNat n => exact mul_nat h k gx (n:=n) hy hq s t
  | negSucc n =>
    obtain ⟨_,du,ou⟩ := hy
    obtain ⟨_,dv,ov⟩ := hq
    obtain ⟨_,mu,su⟩ := reflect_mul h (gx.radial h) du ou s
    obtain ⟨_,mv,sv⟩ := reflect_mul k (gx.flip.radial k) dv ov t
    exact neg h k (mul_nat h k gx du dv mu mv) su sv

#print axioms flip
#print axioms radial
#print axioms natural
#print axioms neg
#print axioms zero
#print axioms step
#print axioms add
#print axioms sub
#print axioms mul
end SignedMatch
end Concise.NativeIncidenceDiagram.LocalBook.Profile
