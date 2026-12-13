import NativeProfileTables

/-! One-sided coverage suffices to recover every finite scalar drawing
on the other side. At an inverse node the target drawing forces the
source denominator to be nonzero. -/
set_option genInjectivity false
set_option maxHeartbeats 3000000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin)
variable {X Y : Type} {Q : X → X → Prop} {R : Y → Y → Prop}
  {e f i : X} {a b c p : Y}

theorem Covers.preimage (d : Covers Q e f i R a b c) (h : Three Q e f i)
    (k : Three R a b c) (t : GaussianTerm) (dp : t.Draw R a b c p) :
    ∃ x, t.Draw Q e f i x ∧ Link Q e f i R a b c x p := by
  suffices ∃ x, t.Draw Q e f i x by
    obtain ⟨x,dx⟩ := this
    exact ⟨x,dx,d.draw h k dx dp⟩
  obtain ⟨_,moves,mirror,proj,_⟩ := h.ground
  obtain ⟨o,ho⟩ := mirror.origin
  induction t generalizing p with
  | zero => exact ⟨o,ho⟩
  | one => exact ⟨e,rfl⟩
  | imag => exact ⟨i,rfl⟩
  | neg _ ih =>
    obtain ⟨_,u,_⟩ := dp
    obtain ⟨_,dx⟩ := ih u
    obtain ⟨_,op⟩ := moves.solve ho (term_axis h dx) (PencilMoves.zero_axis ho)
    exact ⟨_,_,dx,o,ho,op⟩
  | add _ _ ih jh =>
    obtain ⟨_,u,_,v,_⟩ := dp
    obtain ⟨_,dx⟩ := ih u
    obtain ⟨_,dy⟩ := jh v
    obtain ⟨_,s⟩ := moves.sum_exists ho (term_axis h dx) (term_axis h dy)
    exact ⟨_,_,dx,_,dy,s⟩
  | mul _ _ ih jh =>
    obtain ⟨_,u,_,v,_⟩ := dp
    obtain ⟨_,dx⟩ := ih u
    obtain ⟨_,dy⟩ := jh v
    obtain ⟨_,s⟩ := moves.product_exists mirror proj (term_axis h dx) (term_axis h dy)
    exact ⟨_,_,dx,_,dy,s⟩
  | inv _ ih =>
    obtain ⟨_,u,inv⟩ := dp
    obtain ⟨x,dx⟩ := ih u
    obtain ⟨_,m,r,s,_⟩ := k.ground
    have link := d.draw h k dx u
    have nz : ¬ Origin Q x := fun z =>
      (m.factors_nonzero r s inv (m.unit_from_reflection r)).1 (((d.scalar h k).origin link).mp z)
    obtain ⟨_,_,_,prod,_⟩ := (h.inverse x link.1).mp nz
    exact ⟨_,x,dx,prod⟩

#print axioms Covers.preimage
end Concise.NativeIncidenceDiagram.LocalBook.Profile
