import NativeFrameCalculus

/-! Arithmetic on the first radial. The laws name only incidence
and the unit. The exponent is an external natural index. The truth
tables are stated directly at the two idempotents. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective
open NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop} {e f i : X}

structure Arithmetic (Q : X → X → Prop) (e : X) : Prop where
  zero : ∃ o, Origin Q o ∧ Radial Q e o ∧ o≠e ∧ ∀ z, Origin Q z → z=o
  one : Radial Q e e
  plus : ∀ x y, Radial Q e x → Radial Q e y → AxisValue Q e (Projective.plus Q e x y)
  times : ∀ x y, Radial Q e x → Radial Q e y → AxisValue Q e (Projective.times Q e x y)
  difference : ∀ x y, Radial Q e x → Radial Q e y → AxisValue Q e (Projective.minus Q e x y)
  opposite : ∀ x, Radial Q e x → AxisValue Q e (Projective.opposite Q e x)
  conjugate : ∀ x, Radial Q e x → AxisValue Q e (Projective.star Q e x)
  power : ∀ x n, Radial Q e x → AxisValue Q e (Projective.power Q e x n)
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

private theorem value {A B : X → Prop} (eq : ∀ z, A z ↔ B z) (v : AxisValue Q e B) :
    AxisValue Q e A := by
  obtain ⟨z,rz,h,one⟩ := v
  exact ⟨z,rz,(eq z).mpr h,fun w hw => one w ((eq w).mp hw)⟩

private theorem transport {A B C D : Prop} (l : A ↔ B) (r : C ↔ D) (eq : B ↔ D) : A ↔ C :=
  l.trans (eq.trans r.symm)

theorem arithmetic (h : Three Q e f i) : Arithmetic Q e := by
  have a := h.drawing_arithmetic
  have add := projective_plus h
  have mul := projective_times h
  refine {
    zero := a.zero
    one := a.one
    plus := fun x y rx ry => value (add x y) (a.plus x y rx ry)
    times := fun x y rx ry => value (mul x y) (a.times x y rx ry)
    difference := fun x y rx ry => value (minus_iff h x y) (a.difference x y rx ry)
    opposite := fun x rx => value (opposite_iff h x) (a.opposite x rx)
    conjugate := fun x rx => value (star_iff h x) (a.conjugate x rx)
    power := fun x n rx => value (power_iff h x n) (a.power x n rx)
    identities := ?_
    commutative := ?_
    plus_assoc := ?_
    times_assoc := ?_
    distributive := ?_
    subtract := ?_
    involution := fun x y c => (star_iff h y x).mpr (a.involution x y ((star_iff h x y).mp c))
    conjugate_ops := ?_
    truth := ?_
    inverse := fun _ => inverse_laws h
    bits := bit_iff h
    complement := ?_ }
  · intro o x ho rx
    obtain ⟨p,m,z⟩ := a.identities o x ho rx
    exact ⟨(add _ _ _).mpr p,(mul _ _ _).mpr m,(mul _ _ _).mpr z⟩
  · intro x y t rx ry
    obtain ⟨p,m⟩ := a.commutative x y t rx ry
    exact ⟨transport (add _ _ _) (add _ _ _) p,transport (mul _ _ _) (mul _ _ _) m⟩
  · intro x y z s r t rx ry rz u v
    exact transport (add _ _ _) (add _ _ _) (a.plus_assoc x y z s r t rx ry rz
      ((add _ _ _).mp u) ((add _ _ _).mp v))
  · intro x y z s r t rx ry rz u v
    exact transport (mul _ _ _) (mul _ _ _) (a.times_assoc x y z s r t rx ry rz
      ((mul _ _ _).mp u) ((mul _ _ _).mp v))
  · intro x y z s p q t rx ry rz u v w
    exact transport (mul _ _ _) (add _ _ _) (a.distributive x y z s p q t rx ry rz
      ((add _ _ _).mp u) ((mul _ _ _).mp v) ((mul _ _ _).mp w))
  · intro x y n z rx ry op
    exact transport (minus_iff h _ _ _) (add _ _ _)
      (a.subtract x y n z rx ry ((opposite_iff h y n).mp op))
  · intro x y z b c d xb yc zd
    obtain ⟨p,m⟩ := a.conjugate_ops x y z b c d ((star_iff h x b).mp xb)
      ((star_iff h y c).mp yc) ((star_iff h z d).mp zd)
    exact ⟨transport (add _ _ _) (add _ _ _) p,transport (mul _ _ _) (mul _ _ _) m⟩
  · intro o ho z
    obtain ⟨b₀,b₁,b₂,b₃,c₀,c₁,c₂,c₃⟩ := a.truth o ho z
    exact ⟨(both_iff h _ _ _).trans b₀,(both_iff h _ _ _).trans b₁,
      (both_iff h _ _ _).trans b₂,(both_iff h _ _ _).trans b₃,
      (either_iff h _ _ _).trans c₀,(either_iff h _ _ _).trans c₁,
      (either_iff h _ _ _).trans c₂,(either_iff h _ _ _).trans c₃⟩
  · intro o ho z
    exact ⟨(minus_iff h _ _ _).trans (h.bit_not ho false z),
      (minus_iff h _ _ _).trans (h.bit_not ho true z)⟩

#print axioms Arithmetic
#print axioms arithmetic
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective
