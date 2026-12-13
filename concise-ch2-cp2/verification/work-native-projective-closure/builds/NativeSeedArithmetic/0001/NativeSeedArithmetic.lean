import NativeSeedArithmeticBase

/-! Field and Boolean operations on the first ray. Every graph in
the statement takes its inputs and outputs from points. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidencePlane (Origin Radial Plus Times Opposite Difference Conjugate Inverse Bit)
open PencilMoves (zero_axis product_axis cancel_factor)
open Projective (minus opposite star inverse bit both either)
variable {X : Type} {Q : X → X → Prop}
variable {e f i x y z o a b c t s : X}

structure RingLaws (Q : X → X → Prop) (e : X) : Prop where
  zero : ∃ o, Origin Q o ∧ Radial Q e o ∧ o≠e ∧ ∀ z, Origin Q z → z=o
  one : Radial Q e e
  plus : ∀ x y, Radial Q e x → Radial Q e y → AxisValue Q e (Projective.plus Q e x y)
  times : ∀ x y, Radial Q e x → Radial Q e y → AxisValue Q e (Projective.times Q e x y)
  difference : ∀ x y, Radial Q e x → Radial Q e y → AxisValue Q e (Projective.minus Q e x y)
  opposite : ∀ x, Radial Q e x → AxisValue Q e (Projective.opposite Q e x)
  conjugate : ∀ x, Radial Q e x → AxisValue Q e (Projective.star Q e x)
  identities : ∀ o x, Origin Q o → Radial Q e x →
    Projective.plus Q e x o x ∧ Projective.times Q e x e x ∧ Projective.times Q e x o o
  commutative : ∀ x y t, Radial Q e x → Radial Q e y →
    (Projective.plus Q e x y t ↔ Projective.plus Q e y x t) ∧
    (Projective.times Q e x y t ↔ Projective.times Q e y x t)
  plus_assoc : ∀ x y z s r t, Radial Q e x → Radial Q e y → Radial Q e z →
    Projective.plus Q e x y s → Projective.plus Q e y z r →
    (Projective.plus Q e s z t ↔ Projective.plus Q e x r t)
  times_assoc : ∀ x y z s r t, Radial Q e x → Radial Q e y → Radial Q e z →
    Projective.times Q e x y s → Projective.times Q e y z r →
    (Projective.times Q e s z t ↔ Projective.times Q e x r t)
  distributive : ∀ x y z s p q t, Radial Q e x → Radial Q e y → Radial Q e z →
    Projective.plus Q e y z s → Projective.times Q e x y p → Projective.times Q e x z q →
    (Projective.times Q e x s t ↔ Projective.plus Q e p q t)
  subtract : ∀ x y n z, Radial Q e x → Radial Q e y → Projective.opposite Q e y n →
    (Projective.minus Q e x y z ↔ Projective.plus Q e x n z)
  involution : ∀ x y, Projective.star Q e x y → Projective.star Q e y x
  conjugate_ops : ∀ x y z a b c, Projective.star Q e x a → Projective.star Q e y b →
    Projective.star Q e z c →
    (Projective.plus Q e x y z ↔ Projective.plus Q e a b c) ∧
    (Projective.times Q e x y z ↔ Projective.times Q e a b c)
  truth : ∀ o, Origin Q o → ∀ z,
    (Projective.both Q e o o z ↔ z=o) ∧ (Projective.both Q e o e z ↔ z=o) ∧
    (Projective.both Q e e o z ↔ z=o) ∧ (Projective.both Q e e e z ↔ z=e) ∧
    (Projective.either Q e o o z ↔ z=o) ∧ (Projective.either Q e o e z ↔ z=e) ∧
    (Projective.either Q e e o z ↔ z=e) ∧ (Projective.either Q e e e z ↔ z=e)
  inverse : ∀ x, Radial Q e x → (¬ Origin Q x ↔ ∃ y, Radial Q e y ∧ ¬ Origin Q y ∧
    Projective.inverse Q e x y ∧ Projective.inverse Q e y x ∧
    (∀ z, Projective.inverse Q e x z ∨ Projective.inverse Q e z x → z=y) ∧
    ∀ b c d, Projective.times Q e y b c → Projective.times Q e x c d → b=d)
  bits : ∀ x, bit Q e x ↔ Origin Q x ∨ x=e
  complement : ∀ o, Origin Q o → ∀ z, (minus Q e e o z ↔ z=e) ∧ (minus Q e e e z ↔ z=o)

namespace ReciprocalPanel

private theorem coincide {A B : X → Prop} (ha : ∃ x, A x) (hb : ∃ y, B y)
    (equal : ∀ {x y}, A x → B y → x=y) : A z ↔ B z := by
  obtain ⟨_,u⟩ := ha
  obtain ⟨_,v⟩ := hb
  exact ⟨fun a => (equal a v).symm ▸ v,fun b => equal u b ▸ u⟩

private theorem transfer {A B C D : Prop} (u : A ↔ B) (v : C ↔ D) (g : B ↔ D) : A ↔ C :=
  u.trans (g.trans v.symm)

variable (h : ReciprocalPanel Q e f i)
include h

theorem gates (hx : bit Q e x) (hy : bit Q e y) (hs : Plus Q e f x y s)
    (ha : Times Q e f x y a) (hb : Plus Q e f a b s) (z : X) :
    (both Q e x y z ↔ z=a) ∧ (either Q e x y z ↔ z=b) := by
  obtain ⟨_,p,r,pr⟩ := h.toPanel
  obtain ⟨_,ho⟩ := r.origin
  have ray := p.full_rays r pr
  refine ⟨⟨fun g => ray.single ((h.times_iff _ _ _).mp g.2.2) ha,
    fun eq => ⟨hx,hy,(h.times_iff _ _ _).mpr (eq.symm ▸ ha)⟩⟩,
    ?_,fun eq => ⟨hx,hy,s,a,(h.plus_iff _ _ _).mpr hs,(h.times_iff _ _ _).mpr ha,
      (h.plus_iff _ _ _).mpr (eq.symm ▸ hb)⟩⟩
  rintro ⟨_,_,_,_,u,v,w⟩
  obtain rfl := p.single ho ((h.plus_iff _ _ _).mp u) hs
  obtain rfl := ray.single ((h.times_iff _ _ _).mp v) ha
  exact p.cancel ho ((h.plus_iff _ _ _).mp w) hb

theorem ring : RingLaws Q e := by
  obtain ⟨_,p,r,pr⟩ := h.toPanel
  obtain ⟨o,ho⟩ := r.origin
  have er : Radial Q e e := .inl rfl
  have ray := p.full_rays r pr
  have add := h.plus_iff
  have mul := h.times_iff
  have cj := h.star_iff
  refine {
    zero := ⟨o,ho,zero_axis ho,fun eq => ray.unit (eq ▸ ho),fun _ g => p.zero_unique g ho⟩
    one := er
    plus := ?_
    times := ?_
    difference := ?_
    opposite := ?_
    conjugate := ?_
    identities := fun _ _ hz rx => ⟨(add _ _ _).mpr (p.plus_zero rx hz),
      (mul _ _ _).mpr (p.times_one r rx),(mul _ _ _).mpr (h.mul_zero rx hz)⟩
    commutative := fun _ _ _ _ _ =>
      ⟨transfer (add _ _ _) (add _ _ _) ⟨p.commute ho,p.commute ho⟩,
       transfer (mul _ _ _) (mul _ _ _) ⟨h.drawing_comm,h.drawing_comm⟩⟩
    plus_assoc := ?_
    times_assoc := ?_
    distributive := ?_
    subtract := ?_
    involution := fun _ _ c =>
      (cj _ _).mpr (p.conj_involutive r pr h.no_box ((cj _ _).mp c))
    conjugate_ops := ?_
    truth := ?_
    inverse := fun _ => h.inverse_laws
    bits := h.bit_iff
    complement := ?_ }
  · intro x y rx ry
    obtain ⟨z,a⟩ := p.sum_exists ho rx ry
    exact ⟨z,a.1,(add _ _ _).mpr a,fun _ b => p.single ho ((add _ _ _).mp b) a⟩
  · intro x y rx ry
    obtain ⟨z,a⟩ := p.product_exists r pr rx ry
    exact ⟨z,product_axis a,(mul _ _ _).mpr a,fun _ b => ray.single ((mul _ _ _).mp b) a⟩
  · intro x y rx ry
    obtain ⟨z,a⟩ := p.solve ho ry rx
    exact ⟨z,((p.vertical ho).mpr a).axes.2.1,(add _ _ _).mpr a,
      fun _ b => p.cancel ho ((add _ _ _).mp b) a⟩
  · intro x rx
    obtain ⟨z,a⟩ := p.solve ho rx (zero_axis ho)
    refine ⟨z,((p.vertical ho).mpr a).axes.2.1,⟨o,ho,(add _ _ _).mpr a⟩,?_⟩
    rintro _ ⟨_,zero,b⟩
    exact p.cancel ho (p.zero_unique zero ho ▸ (add _ _ _).mp b) a
  · intro x rx
    obtain ⟨z,a⟩ := p.conjugate_exists r rx
    exact ⟨z,a.2.1,(cj _ _).mpr a,fun _ b => r.functional p.grid r.origin p.make ((cj _ _).mp b) a⟩
  · intro x y z s t w rx _ rz u v
    have a := (add _ _ _).mp u
    have b := (add _ _ _).mp v
    exact transfer (add _ _ _) (add _ _ _) (coincide (p.sum_exists ho a.1 rz)
      (p.sum_exists ho rx b.1) (p.add_assoc r pr h.no_box a b))
  · intro x y z s t w rx _ rz u v
    have a := (mul _ _ _).mp u
    have b := (mul _ _ _).mp v
    exact transfer (mul _ _ _) (mul _ _ _) (coincide (p.product_exists r pr (product_axis a) rz)
      (p.product_exists r pr rx (product_axis b)) (p.mul_assoc r pr h.no_box a b))
  · intro x y z s a b t rx _ _ u v w
    have sum := (add _ _ _).mp u
    have left := (mul _ _ _).mp v
    have right := (mul _ _ _).mp w
    exact transfer (mul _ _ _) (add _ _ _) (coincide (p.product_exists r pr rx sum.1)
      (p.sum_exists ho (product_axis left) (product_axis right))
      (fun g k => p.single ho (p.left_dist r pr h.no_box sum left right g) k))
  · rintro x y n z rx ry ⟨w,hw,v⟩
    have a := (add _ _ _).mp v
    have rn := ((p.vertical ho).mpr a).axes.2.1
    apply transfer (add _ _ _) (add _ _ _)
    apply coincide (p.solve ho ry rx) (p.sum_exists ho rx rn)
    intro b c g k
    have rb := ((p.vertical ho).mpr g).axes.2.1
    exact (p.add_assoc r pr h.no_box (p.commute ho g) a k (p.plus_zero rb hw)).symm
  · intro x y z a b c u v w
    have xa := (cj _ _).mp u
    have yb := (cj _ _).mp v
    have zc := (cj _ _).mp w
    exact ⟨transfer (add _ _ _) (add _ _ _) (p.conj_plus r xa yb zc),
      transfer (mul _ _ _) (mul _ _ _) (p.conj_times r xa yb zc)⟩
  · intro w hw z
    have bw := (h.bit_iff w).mpr (.inl hw)
    have be := (h.bit_iff e).mpr (.inr rfl)
    have wr : Radial Q e w := zero_axis hw
    have ww := p.plus_zero wr hw
    have ew := p.plus_zero er hw
    have we := p.commute hw ew
    obtain ⟨_,ee⟩ := p.sum_exists hw er er
    have a := h.gates bw bw ww (h.mul_zero wr hw) ww z
    have b := h.gates bw be we (p.times_one r wr) we z
    have c := h.gates be bw ew (h.mul_zero er hw) we z
    have d := h.gates be be ee (p.times_one r er) ee z
    exact ⟨a.1,b.1,c.1,d.1,a.2,b.2,c.2,d.2⟩
  · intro w hw z
    have ew := p.plus_zero er hw
    have we := p.commute hw ew
    exact ⟨⟨fun a => p.cancel hw ((add _ _ _).mp a) we,fun eq => (add _ _ _).mpr (eq.symm ▸ we)⟩,
      ⟨fun a => p.cancel hw ((add _ _ _).mp a) ew,fun eq => (add _ _ _).mpr (eq.symm ▸ ew)⟩⟩

end ReciprocalPanel

#print axioms RingLaws
#print axioms ReciprocalPanel.gates
#print axioms ReciprocalPanel.ring
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed

