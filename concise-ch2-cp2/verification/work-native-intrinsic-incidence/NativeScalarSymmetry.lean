import NativeOperationTransport

/-! Marked incidence bijections act by one scalar symmetry on both
coordinates. Conversely every such scalar symmetry realizes a unique
point map between the two marked charts. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 2200000
namespace Concise.NativeIncidenceDiagram
open NativeCompletedScalarAlgebra
open NativeIncidencePlane (ChartMap)
variable {X Y : Type} {Q : X → X → Prop} {R : Y → Y → Prop}

/-- A bijection of the completed scalars respecting the field operations
and conjugation. The properties are derived from the incidence graphs. -/
structure ScalarSymmetry (σ : Scalar → Scalar) : Prop where
  inj : ∀ {a b}, σ a=σ b → a=b
  onto : ∀ b, ∃ a, σ a=b
  zero : σ 0=0
  one : σ 1=1
  add : ∀ a b, σ (a+b)=σ a+σ b
  mul : ∀ a b, σ (a*b)=σ a*σ b
  conjugate : ∀ a, σ (star a)=star (σ a)

namespace Relabel
variable (r : Relabel Q R) (C : ChartMap Q) (D : ChartMap R)

def Acts (σ : Scalar → Scalar) : Prop :=
  ∀ a b, r.send (C.xy a b)=D.xy (σ a) (σ b)

theorem semilinear (he : r.send C.E=D.E) (hf : r.send C.F=D.F) :
    ∃ σ, ScalarSymmetry σ ∧ r.Acts C D σ ∧ ∀ τ, r.Acts C D τ → ∀ x, τ x=σ x := by
  have axis (a : Scalar) : ∃ b, r.send (C.axisPoint a)=D.axisPoint b := by
    apply (D.axis _).mp
    rw [← he]
    exact (r.radial _ _).mp (C.on_axis a)
  let σ (a : Scalar) := Classical.choose (axis a)
  have ha (a : Scalar) : r.send (C.axisPoint a)=D.axisPoint (σ a) :=
    Classical.choose_spec (axis a)
  have action : r.Acts C D σ := by
    intro a b
    have hg := (r.grid C.E C.F (C.axisPoint a) (C.axisPoint b) (C.xy a b)).mp
      ((C.grid _ _ _).mpr rfl)
    rw [he,hf,ha,ha] at hg
    exact (D.grid _ _ _).mp hg
  refine ⟨σ,⟨?_,?_,?_,?_,?_,?_,?_⟩,action,?_⟩
  · intro a b h
    apply (C.axis_eq _ _).mp
    apply r.inj
    rw [ha,ha,h]
  · intro b
    obtain ⟨x,hx⟩ := r.onto (D.axisPoint b)
    have hr := (r.radial C.E x).mpr (by rw [he,hx]; exact D.on_axis b)
    obtain ⟨a,rfl⟩ := (C.axis _).mp hr
    exact ⟨a,(D.axis_eq _ _).mp ((ha a).symm.trans hx)⟩
  · have hz := (r.origin (C.axisPoint 0)).mp ((C.origin _).mpr rfl)
    exact (D.axis_eq _ _).mp ((ha 0).symm.trans ((D.origin _).mp hz))
  · exact (D.axis_eq _ _).mp ((ha 1).symm.trans he)
  · intro a b
    have hp := (r.plus C.E C.F (C.axisPoint a) (C.axisPoint b) (C.axisPoint (a+b))).mp
      ((C.plus _ _ _).mpr rfl)
    rw [he,hf,ha,ha,ha] at hp
    exact (D.axis_eq _ _).mp ((D.plus _ _ _).mp hp)
  · intro a b
    have ht := (r.times C.E C.F (C.axisPoint a) (C.axisPoint b) (C.axisPoint (a*b))).mp
      ((C.times _ _ _).mpr rfl)
    rw [he,hf,ha,ha,ha] at ht
    exact (D.axis_eq _ _).mp ((D.times _ _ _).mp ht)
  · intro a
    have hc := (r.conjugate C.E C.F (C.axisPoint a) (C.axisPoint (star a))).mp
      ((C.conjugate _ _).mpr rfl)
    rw [he,hf,ha,ha] at hc
    exact (D.axis_eq _ _).mp ((D.conjugate _ _).mp hc)
  · intro τ ht a
    exact ((D.xy_iff _ _ _ _).mp ((ht a 0).symm.trans (action a 0))).1

end Relabel

namespace ScalarSymmetry
variable {σ : Scalar → Scalar} (h : ScalarSymmetry σ)
include h

theorem incident (a b c d : Scalar) :
    1+(a*star c+b*star d)=0 ↔ 1+(σ a*star (σ c)+σ b*star (σ d))=0 := by
  have eq : σ (1+(a*star c+b*star d))=σ 0 ↔ 1+(a*star c+b*star d)=0 :=
    ⟨h.inj,congrArg σ⟩
  rw [h.add,h.one,h.add,h.mul,h.mul,h.conjugate,h.conjugate,h.zero] at eq
  exact eq.symm

theorem realize (C : ChartMap Q) (D : ChartMap R) :
    ∃ r : Relabel Q R, r.send C.E=D.E ∧ r.send C.F=D.F ∧ r.Acts C D σ ∧
      ∀ s : Relabel Q R, s.Acts C D σ → ∀ x, s.send x=r.send x := by
  have image (x : X) : ∃ y, ∀ a b, x=C.xy a b → y=D.xy (σ a) (σ b) := by
    obtain ⟨c,d,rfl⟩ := C.exists_xy x
    refine ⟨D.xy (σ c) (σ d),?_⟩
    intro a b he
    obtain ⟨rfl,rfl⟩ := (C.xy_iff _ _ _ _).mp he
    rfl
  let send (x : X) := Classical.choose (image x)
  have action (a b : Scalar) : send (C.xy a b)=D.xy (σ a) (σ b) :=
    Classical.choose_spec (image _) _ _ rfl
  have inj {x y : X} (he : send x=send y) : x=y := by
    obtain ⟨a,b,rfl⟩ := C.exists_xy x
    obtain ⟨c,d,rfl⟩ := C.exists_xy y
    rw [action,action,D.xy_iff] at he
    exact (C.xy_iff _ _ _ _).mpr ⟨h.inj he.1,h.inj he.2⟩
  have onto (y : Y) : ∃ x, send x=y := by
    obtain ⟨a,b,rfl⟩ := D.exists_xy y
    obtain ⟨c,rfl⟩ := h.onto a
    obtain ⟨d,rfl⟩ := h.onto b
    exact ⟨_,action c d⟩
  have respects (x y : X) : Q x y ↔ R (send x) (send y) := by
    obtain ⟨a,b,rfl⟩ := C.exists_xy x
    obtain ⟨c,d,rfl⟩ := C.exists_xy y
    rw [action,action,C.incident,D.incident]
    exact h.incident a b c d
  refine ⟨⟨send,inj,onto,respects⟩,?_,?_,action,?_⟩
  · change send (C.xy 1 0)=D.xy 1 0
    rw [action,h.zero,h.one]
  · change send (C.xy 0 1)=D.xy 0 1
    rw [action,h.zero,h.one]
  · intro s hs x
    obtain ⟨a,b,rfl⟩ := C.exists_xy x
    exact (hs a b).trans (action a b).symm

end ScalarSymmetry

#print axioms Relabel.semilinear
#print axioms ScalarSymmetry.realize
end Concise.NativeIncidenceDiagram
