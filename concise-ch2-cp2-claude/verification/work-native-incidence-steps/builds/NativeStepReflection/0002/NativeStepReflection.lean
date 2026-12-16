import NativeReplaySolution

/-! An incidence bijection may implement reflection on an entire pencil.
Its polarity test compares incidence with a ray meeting the opposite
unit strip. Surjectivity and the zero strip determine every value on the
axis. No involution, arithmetic compatibility or transport through
division is required in the definition. -/
set_option genInjectivity false
set_option maxHeartbeats 1800000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (ChartMap Origin Radial Grid Plus Times Opposite Conjugate Same)
variable {X : Type} {Q : X → X → Prop} {e f i : X}

def Reflection (Q : X → X → Prop) (e f i : X) :=
  ∃ r : Relabel Q Q, r.send e=e ∧ r.send f=f ∧ Opposite Q e f i (r.send i) ∧
    ∀ x w, Radial Q e x → Radial Q e w →
      (Q w x ↔ ∃ c, Times Q e f w (r.send x) c ∧ Opposite Q e f e c)

open NativeCauchyScalars (imag)
open NativeCompletedScalarAlgebra (Scalar star star_zero)

theorem chart_reflection (C : ChartMap Q) : Reflection Q C.E C.F (C.axisPoint imag) := by
  obtain ⟨r,he,hf,h,_⟩ := ScalarSymmetry.conjugation.realize C C
  have axis (a : Scalar) : r.send (C.axisPoint a)=C.axisPoint (star a) := by
    rw [ChartMap.axisPoint,h,star_zero]
    rfl
  refine ⟨r,he,hf,(C.opposite imag _).mpr ((axis imag).trans
    (congrArg C.axisPoint NativeCauchyScalars.star_imag)),?_⟩
  intro x w hx hw
  obtain ⟨a,rfl⟩ := (C.axis _).mp hx
  exact ((C.conjugate a _).mpr (axis a)).2.2 w hw

namespace Reflection

private theorem zero_axis {o : X} (ho : Origin Q o) : Radial Q e o :=
  .inr (fun ⟨z,_,h⟩ => ho z h)

/-- Two possible readings can be compared on the input side of the
conjugation graph, where the strip separates the incidence tests. -/
theorem graph (p : LeanPencils Q e f) (o : ∃ z, Origin Q z)
    (make : ∀ x y, Radial Q e x → Radial Q e y → ∃ z, Grid Q e f x y z)
    (r : Relabel Q Q) (he : r.send e=e)
    (test : ∀ x w, Radial Q e x → Radial Q e w →
      (Q w x ↔ ∃ c, Times Q e f w (r.send x) c ∧ Opposite Q e f e c))
    (x y : X) : Conjugate Q e f x y ↔ Radial Q e x ∧ y=r.send x := by
  have image (a : X) (ha : Radial Q e a) : Conjugate Q e f a (r.send a) := by
    have h := (r.radial _ _).mp ha
    rw [he] at h
    exact ⟨ha,h,fun w => test a w ha⟩
  constructor
  · intro h
    obtain ⟨a,rfl⟩ := r.onto y
    have ha := (r.radial e a).mpr (by rw [he]; exact h.2.1)
    obtain ⟨z,hz⟩ := o
    obtain ⟨_,hg⟩ := make a z ha (zero_axis hz)
    exact ⟨h.1,congrArg r.send (p.strip_eq (p.same_star h (image _ ha)) h.1 hz hg)⟩
  · rintro ⟨hx,rfl⟩
    exact image x hx

theorem functional (h : Reflection Q e f i) (p : LeanPencils Q e f)
    (o : ∃ z, Origin Q z)
    (make : ∀ x y, Radial Q e x → Radial Q e y → ∃ z, Grid Q e f x y z)
    {x y z : X} (hy : Conjugate Q e f x y) (hz : Conjugate Q e f x z) : y=z := by
  obtain ⟨r,he,_,_,ht⟩ := h
  have g := graph p o make r he ht
  exact ((g x y).mp hy).2.trans ((g x z).mp hz).2.symm

theorem drawings (h : Reflection Q e f i) (p : LeanPencils Q e f)
    (o : ∃ z, Origin Q z)
    (make : ∀ x y, Radial Q e x → Radial Q e y → ∃ z, Grid Q e f x y z)
    (nonzero : ∀ x y, Times Q e f x y e → ¬ Origin Q x)
    (unique : ∀ x y z, Times Q e f x y e → Times Q e f x z e → y=z)
    (sum : ∀ x y, Drawn Q e f i x → Drawn Q e f i y → ∃ z, Plus Q e f x y z)
    (product : ∀ x y, Drawn Q e f i x → Drawn Q e f i y → ∃ z, Times Q e f x y z)
    (vertical : ∀ x z, Drawn Q e f i x → Grid Q e f x e z → Radial Q f z → Origin Q x)
    (project : ∀ x z, Drawn Q e f i x → Grid Q e f x e z → ¬ Radial Q f z →
      ∃ u y, Grid Q e f e y u ∧ Radial Q u z) : LeanDrawings Q e f i := by
  obtain ⟨r,he,hf,hi,ht⟩ := h
  have g := graph p o make r he ht
  have image (x : X) (hx : Radial Q e x) := (g x _).mpr ⟨hx,rfl⟩
  have move {x y : X} (hxy : DrawPair Q e f i x y) := ((g x y).mp hxy.2.2).2
  refine ⟨sum,product,?_,(g _ _).mpr ⟨.inl rfl,he.symm⟩,⟨_,hi,?_⟩,
    ?_,?_,?_,vertical,project,?_⟩
  · intro z hz
    have hv := (r.origin _).mp hz
    have hs : Same Q e (r.send z) z :=
      fun w _ => ⟨fun hw => False.elim (hv w hw),fun hw => False.elim (hz w hw)⟩
    obtain ⟨_,hg⟩ := make z z (zero_axis hz) (zero_axis hz)
    exact (g _ _).mpr ⟨zero_axis hz,p.strip_eq hs (zero_axis hv) hz hg⟩
  · obtain ⟨_,_,_,_,_,hg,_⟩ := hi
    exact image _ hg.1
  · intro x u z hx hz
    have h' := (r.opposite _ _ _ _).mp hz
    rw [he,hf] at h'
    obtain ⟨_,_,_,_,_,hg,_⟩ := hz
    rw [move hx]
    exact ⟨_,h',image _ hg.2.1⟩
  · intro x u y v z hx hy hz
    have h' := (r.plus _ _ _ _ _).mp hz
    rw [he,hf] at h'
    rw [move hx,move hy]
    exact ⟨_,h',image _ hz.1⟩
  · intro x u y v z hx hy hz
    have h' := (r.times _ _ _ _ _).mp hz
    rw [he,hf] at h'
    obtain ⟨_,_,hg,_⟩ := hz
    rw [move hx,move hy]
    exact ⟨_,h',image _ hg.2.1⟩
  · intro x u y hx hy
    have h' := (r.times _ _ _ _ _).mp hy
    rw [he,hf] at h'
    obtain ⟨_,_,_,hg,_⟩ := hy
    rw [move hx]
    exact ⟨nonzero _ _ h',fun v hv => (g _ _).mpr ⟨hg.2.1,unique _ _ _ hv h'⟩⟩

end Reflection

#print axioms Reflection
#print axioms chart_reflection
#print axioms Reflection.graph
#print axioms Reflection.functional
#print axioms Reflection.drawings
end Concise.NativeIncidenceDiagram
