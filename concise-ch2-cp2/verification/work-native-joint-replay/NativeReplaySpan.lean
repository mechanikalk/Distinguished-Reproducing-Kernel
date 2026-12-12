import NativeReplayRange

/-! One endpoint per radial incidence suffices. If one endpoint is a
label, its polar partner is forced by two common rows and no rectangle.
An isolated point on the radial agrees with the zero strip. -/
set_option genInjectivity false
set_option maxHeartbeats 2200000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (Origin Grid Radial Same Opposite)
open NativeCompletedScalarAlgebra
variable {X : Type} {Q : X → X → Prop} {e f i x : X} {s : Scalar → X}

theorem reached_iff : Reached Q e f i x ↔ ∃ a, Named Q e f i a x := by
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨a,ha⟩ := drawsTo_iff.mp hu
    exact ⟨_,a,u,rfl,ha⟩
  · rintro ⟨_,_,_,_,hu⟩
    exact ⟨_,hu.drawsTo⟩

def DenseAxis (Q : X → X → Prop) (e f i : X) :=
  ∀ x, Radial Q e x → Reached Q e f i x

namespace PartialAxis
variable (h : PartialAxis Q e f s)
include h

theorem radial (a : Scalar) : Radial Q e (s a) := (h.conjugate _).1

theorem make (a b : Scalar) : ∃ z, Grid Q e f (s a) (s b) z := by
  obtain ⟨z,_,hz,_⟩ := (h.add a b).2
  exact ⟨z,hz⟩

theorem edge (a b : Scalar) (ha : 1+a*star b=0) : Q (s a) (s b) := by
  have hp := h.add 1 (-1)
  rw [h.one,show (1 : Scalar)+ -1=0 by grind only] at hp
  have ho : Opposite Q e f e (s (-1)) := ⟨_,h.zero,hp⟩
  have hm := h.mul a (star b)
  rw [show a*star b= -1 by grind only] at hm
  exact ((h.conjugate b).2.2 _ (h.radial a)).mpr ⟨_,hm,ho⟩

theorem partner (p : LeanPencils Q e f) (hb : ¬ Box Q)
    (hx : Radial Q e x) {b : Scalar} (he : Q x (s b)) : ∃ a, s a=x := by
  have hbx := p.reverse _ _ (h.radial _) he
  have hn : b≠0 := by rintro rfl; exact h.zero _ hbx
  have hi := NativeCauchyScalarInverse.mul_inverse_cancel b hn
  let a := star (-b⁻¹)
  have ha : Q (s b) (s a) := h.edge b a (by unfold a; rw [star_involutive]; grind only)
  obtain ⟨z,hz⟩ := h.make b 1
  have he' : Q (s 1) (s (-1)) := h.edge 1 (-1) (by rw [star_neg,star_one]; grind only)
  have hne : z≠s b := by
    intro eq
    exact p.off_axis h.make h.zero he' (eq ▸ hz)
  refine ⟨a,Classical.byContradiction fun ne => ?_⟩
  exact hb ⟨z,s b,s a,x,hne,ne,(hz.2.2.1 _ (h.radial _)).mp ha,ha,
    (hz.2.2.1 _ hx).mp hbx,hbx⟩

theorem spans (p : LeanPencils Q e f) (hb : ¬ Box Q)
    (hs : ∀ a x, Named Q e f i a x ↔ x=s a) (m : MeetsEdges Q e f i)
    (x : X) (hx : Radial Q e x) : ∃ a, s a=x := by
  have label (y) (hy : Reached Q e f i y) : ∃ a, s a=y := by
    obtain ⟨a,ha⟩ := reached_iff.mp hy
    exact ⟨_,((hs a _).mp ha).symm⟩
  by_cases he : ∃ y, Radial Q e y ∧ Q x y
  · obtain ⟨y,hy,hxy⟩ := he
    rcases m x y hx hy hxy with hu|hu
    · exact label _ hu
    · obtain ⟨b,rfl⟩ := label y hu
      exact h.partner p hb hx hxy
  · have same : Same Q e x (s 0) :=
      fun w hw => ⟨fun g => False.elim (he ⟨w,hw,g⟩),fun g => False.elim (h.zero w g)⟩
    obtain ⟨_,hg⟩ := h.make 0 0
    exact ⟨0,p.strip_eq same hx h.zero hg⟩

end PartialAxis

theorem HasPartialAxis.dense (h : HasPartialAxis Q e f i) (p : LeanPencils Q e f)
    (hb : ¬ Box Q) (m : MeetsEdges Q e f i) : DenseAxis Q e f i := by
  obtain ⟨s,hs,eq⟩ := h
  intro x hx
  obtain ⟨a,rfl⟩ := hs.spans p hb eq m x hx
  exact reached_iff.mpr ⟨a,(eq _ _).mpr rfl⟩

#print axioms DenseAxis
#print axioms PartialAxis.partner
#print axioms PartialAxis.spans
#print axioms HasPartialAxis.dense
end Concise.NativeIncidenceDiagram
