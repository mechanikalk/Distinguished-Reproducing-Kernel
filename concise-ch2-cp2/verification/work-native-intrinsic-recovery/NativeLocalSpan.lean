import NativeStepSolution

/-! Radial edge uniqueness follows from the reflected polarity and
projection to the unit column. One named endpoint per edge therefore
fills the entire first radial before any global dimension bound. -/
set_option genInjectivity false
set_option maxHeartbeats 2100000
namespace Concise.NativeIncidenceDiagram.PencilMoves
open NativeIncidencePlane (Radial Same Times)
open NativeCompletedScalarAlgebra (Scalar star star_involutive)
open NativeCauchyScalars (imag)
variable {X : Type} {Q : X → X → Prop} {e f i x y z : X} {s : Scalar → X}
variable (p : PencilMoves Q e f)

omit p in
theorem cancel_factor (g : Rays Q e f) {u : X}
    (hx : ¬ NativeIncidencePlane.Origin Q x)
    (hy : Times Q e f x y u) (hz : Times Q e f x z u) : y=z := by
  obtain ⟨a,b,ha,hb,hr⟩ := hy
  obtain ⟨c,d,hc,hd,ht⟩ := hz
  obtain ⟨_,_,_,_,eq⟩ := g.sectionAt _ _ _ _ ha (fun h => hx h.1) hb.1
  exact (eq _ _ _ ha hb hr).trans (eq _ _ _ hc hd ht).symm

include p

theorem radial_neighbor (r : Reflection Q e f i) (g : Rays Q e f)
    (hx : Radial Q e x) (hy : Radial Q e y) (hz : Radial Q e z)
    (hxy : Q x y) (hxz : Q x z) : y=z := by
  obtain ⟨u,_,_,_,hu⟩ := r
  obtain ⟨a,ha,o,ho,hp⟩ := (hu _ _ hy hx).mp hxy
  obtain ⟨b,hb,w,hw,hq⟩ := (hu _ _ hz hx).mp hxz
  obtain rfl := p.zero_unique ho hw
  obtain rfl := p.cancel ho hp hq
  exact u.inj (cancel_factor g (fun h => h _ hxy) ha hb)

theorem edge_upper (g : Rays Q e f) (h : AxisData Q e f s) {a b : Scalar}
    (he : Q (s a) (s b)) : 1+a*star b=0 := by
  obtain ⟨c,hc,o,ho,hp⟩ := ((h.star b).2.2 _ (h.star a).1).mp he
  have ht := h.add 1 (a*star b)
  rw [h.one] at ht
  rw [g.single hc (h.mul _ _)] at hp
  exact p.grid.inject h ((p.single ho ht hp).trans (p.zero_unique ho h.zero))

theorem local_partner (r : Reflection Q e f i) (g : Rays Q e f)
    (h : PartialAxis Q e f s) (hx : Radial Q e x) {b : Scalar} (he : Q x (s b)) :
    ∃ a, s a=x := by
  have hbx := p.grid.reverse _ _ (h.radial _) he
  have hn : b≠0 := by rintro rfl; exact h.zero _ hbx
  have hi := NativeCauchyScalarInverse.mul_inverse_cancel b hn
  let a := star (-b⁻¹)
  have ha : Q (s b) (s a) := h.edge b a (by unfold a; rw [star_involutive]; grind only)
  exact ⟨a,p.radial_neighbor r g (h.radial _) (h.radial _) hx ha hbx⟩

theorem local_reached (r : Reflection Q e f i) (g : Rays Q e f)
    (h : HasPartialAxis Q e f i) (m : MeetsEdges Q e f i) : DenseAxis Q e f i := by
  obtain ⟨s,hs,eq⟩ := h
  intro x hx
  apply reached_iff.mpr
  by_cases he : ∃ y, Radial Q e y ∧ Q x y
  · obtain ⟨y,hy,hxy⟩ := he
    rcases m x y hx hy hxy with hu|hu
    · exact reached_iff.mp hu
    obtain ⟨b,hb⟩ := reached_iff.mp hu
    rw [(eq _ _).mp hb] at hxy
    obtain ⟨a,ha⟩ := p.local_partner r g hs hx hxy
    exact ⟨a,(eq _ _).mpr ha.symm⟩
  · have same : Same Q e x (s 0) :=
      fun w hw => ⟨fun t => False.elim (he ⟨w,hw,t⟩),fun t => False.elim (hs.zero w t)⟩
    obtain ⟨_,hg⟩ := hs.make 0 0
    exact ⟨0,(eq _ _).mpr (p.grid.strip_eq same hx hs.zero hg).symm⟩

theorem local_partial (r : Reflection Q e f i) (pr : Projection Q e f)
    (h : SparseTests Q e f i) : HasPartialAxis Q e f i ∧ MeetsEdges Q e f i := by
  obtain ⟨d,u,_,c⟩ := p.integer_language r pr h
  obtain ⟨rapid,hits⟩ := c.drawing_tests ((h.clusters p r d u).upgrade p.grid d c)
  have sep : Separates Q e f i := rapid.separates d p.grid
  have lim : Finishes Q e f i := rapid.finishes sep
  have coh : Coherent Q e f i := Finishes.coherent lim sep
  exact ⟨Finishes.partial_axis lim (d.finite coh) rapid coh,hits⟩

theorem local_dense (r : Reflection Q e f i) (pr : Projection Q e f)
    (h : SparseTests Q e f i) : DenseAxis Q e f i := by
  obtain ⟨a,m⟩ := p.local_partial r pr h
  exact p.local_reached r (p.full_rays r pr) a m

theorem local_axis (r : Reflection Q e f i) (pr : Projection Q e f)
    (h : SparseTests Q e f i) : ∃ s, AxisData Q e f s ∧ s imag=i :=
  (p.local_partial r pr h).1.full_axis (p.local_dense r pr h)

#print axioms cancel_factor
#print axioms radial_neighbor
#print axioms edge_upper
#print axioms local_partner
#print axioms local_dense
#print axioms local_axis
end Concise.NativeIncidenceDiagram.PencilMoves
