import NativePolarPencils

/-! Separation of grid labels follows from the behavior of a zero
sum and tests against the axis. No plane map is supplied. -/
set_option genInjectivity false
set_option maxHeartbeats 2100000
namespace Concise.NativeIncidenceDiagram.AxisData
open NativeIncidencePlane (Origin Radial Same Grid Plus Opposite)
open NativeCompletedScalarAlgebra
variable {X : Type} {Q : X → X → Prop} {e f : X} {s : Scalar → X}
variable (h : AxisData Q e f s)
include h

theorem radial (a : Scalar) : Radial Q e (s a) := (h.star a).1

theorem make (a b : Scalar) : ∃ x, Grid Q e f (s a) (s b) x := by
  obtain ⟨x,_,hx,_⟩ := (h.add a b).2
  exact ⟨x,hx⟩

theorem opposite : Opposite Q e f e (s (-1)) := by
  have hp := h.add 1 (-1)
  rw [h.one,show (1+ -1 : Scalar)=0 by grind only] at hp
  exact ⟨_,h.zero,hp⟩

theorem edge (a b : Scalar) (ha : 1+a*NativeCompletedScalarAlgebra.star b=0) :
    Q (s a) (s b) := by
  have hm := h.mul a (NativeCompletedScalarAlgebra.star b)
  rw [show a*NativeCompletedScalarAlgebra.star b= -1 by grind only] at hm
  exact ((h.star b).2.2 _ (h.radial a)).mpr ⟨_,hm,h.opposite⟩

theorem zero_iff (a : Scalar) : Origin Q (s a) ↔ a=0 := by
  constructor
  · intro ho
    apply Classical.byContradiction
    intro hn
    have hi : a*a⁻¹=1 := NativeCauchyScalarInverse.mul_inverse_cancel _ hn
    apply ho _ (h.edge a (NativeCompletedScalarAlgebra.star (-a⁻¹)) ?_)
    rw [star_involutive]
    grind only
  · rintro rfl
    exact h.zero

variable (p : Pencils Q e f)
include p

theorem inject {a b : Scalar} (he : s a=s b) : a=b := by
  have hp := h.add a (-a)
  rw [he,show (a+ -a : Scalar)=0 by grind only] at hp
  have hz := (h.zero_iff _).mp (p.zeroSum _ _ _ _ h.zero hp (h.add b (-a)))
  grind only

theorem axis (a : Scalar) : Grid Q e f (s a) (s 0) (s a) := by
  obtain ⟨x,hx⟩ := h.make a 0
  exact (p.strip _ _ _ h.zero hx) ▸ hx

theorem same_first {a b : Scalar} (he : Same Q e (s a) (s b)) : a=b := by
  have hg := h.axis p b
  have hk : Grid Q e f (s a) (s 0) (s b) :=
    ⟨h.radial _,hg.2.1,he,hg.2.2.2⟩
  exact h.inject p (p.strip _ _ _ h.zero hk).symm

theorem first_label {x : X} {a b c d : Scalar}
    (hx : Grid Q e f (s a) (s b) x) (hy : Grid Q e f (s c) (s d) x) : a=c :=
  h.same_first p fun w hw => (hx.2.2.1 w hw).trans (hy.2.2.1 w hw).symm

theorem labels {x : X} {a b c d : Scalar}
    (hx : Grid Q e f (s a) (s b) x) (hy : Grid Q e f (s c) (s d) x) :
    a=c ∧ b=d := by
  refine ⟨h.first_label p hx hy,h.same_first p ?_⟩
  obtain ⟨u,hu⟩ := h.make b a
  obtain ⟨v,hv⟩ := h.make d c
  intro w hw
  obtain ⟨t,rfl⟩ := h.spans _ hw
  obtain ⟨z,hz⟩ := h.make 0 t
  have ht := h.axis p t
  refine (hu.2.2.1 _ hw).trans (Iff.trans ?_ (hv.2.2.1 _ hw).symm)
  constructor
  · intro hq
    have hm := p.swap _ _ _ _ _ _ _ _ hu ht hx hz (.inr (.inr (.inr h.zero))) hq
    exact p.swap _ _ _ _ _ _ _ _ hy hz hv ht (.inr (.inr (.inl h.zero))) hm
  · intro hq
    have hm := p.swap _ _ _ _ _ _ _ _ hv ht hy hz (.inr (.inr (.inr h.zero))) hq
    exact p.swap _ _ _ _ _ _ _ _ hx hz hu ht (.inr (.inr (.inl h.zero))) hm

theorem points (x : X) : ∃ a b, Grid Q e f (s a) (s b) x := by
  obtain ⟨u,v,hx⟩ := p.cover x
  obtain ⟨a,rfl⟩ := h.spans u hx.1
  obtain ⟨b,rfl⟩ := h.spans v hx.2.1
  exact ⟨a,b,hx⟩

#print axioms edge
#print axioms inject
#print axioms labels
end Concise.NativeIncidenceDiagram.AxisData
