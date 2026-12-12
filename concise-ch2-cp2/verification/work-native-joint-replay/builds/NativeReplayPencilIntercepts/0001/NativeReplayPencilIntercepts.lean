import NativeReplayPencil

/-! Two intercepts and a chord starting on the first radial suffice
for all forward incidences. A second use of the chord condition, now
ending on that radial, excludes a competing value for a zero sum. -/
set_option genInjectivity false
set_option maxHeartbeats 2500000
namespace Concise.NativeIncidenceDiagram.LeanPencils
open NativeIncidencePlane (Grid Origin AddPoint Plus)
open NativeCompletedScalarAlgebra
variable {X : Type} {Q : X → X → Prop} {e f : X} {s : Scalar → X}
  {x y : X} {a b c d : Scalar}
variable (p : LeanPencils Q e f) (h : AxisData Q e f s)

private theorem hit (u : Scalar) (hu : u≠0) :
    ∃ v, 1+u*NativeCompletedScalarAlgebra.star v=0 ∧
      1+v*NativeCompletedScalarAlgebra.star u=0 := by
  have hi : u*u⁻¹=1 := NativeCauchyScalarInverse.mul_inverse_cancel _ hu
  let v := NativeCompletedScalarAlgebra.star (-u⁻¹)
  have he : 1+u*NativeCompletedScalarAlgebra.star v=0 := by
    unfold v
    rw [star_involutive]
    grind only
  have hv := congrArg NativeCompletedScalarAlgebra.star he
  rw [star_add,star_one,star_mul,star_involutive,star_zero] at hv
  exact ⟨v,he,by grind only⟩

include p h

theorem axis (a : Scalar) : Grid Q e f (s a) (s 0) (s a) := by
  obtain ⟨x,hx⟩ := h.make a 0
  exact (p.strip _ _ _ h.zero hx) ▸ hx

theorem lower (hx : Grid Q e f (s a) (s b) x) (hy : Grid Q e f (s c) (s d) y)
    (he : 1+(a*NativeCompletedScalarAlgebra.star c+b*NativeCompletedScalarAlgebra.star d)=0) :
    Q x y := by
  by_cases hd : d=0
  · subst d
    rw [star_zero] at he
    rw [p.strip _ _ _ h.zero hy]
    exact h.horizontal hx (by grind only)
  by_cases hc : c=0
  · subst c
    rw [star_zero] at he
    obtain ⟨w,hw⟩ := h.make b a
    exact (p.vertical_probe hx hw h.zero (p.axis h d) hy).mp (h.edge _ _ (by grind only))
  obtain ⟨r,hr,hr'⟩ := hit c hc
  obtain ⟨t,ht,ht'⟩ := hit d hd
  have h₁ := p.reverse _ _ (h.radial _) (h.horizontal hy hr)
  obtain ⟨z,hz⟩ := h.make 0 t
  obtain ⟨v,hv⟩ := h.make d c
  have h₂ := p.swap _ _ _ _ _ _ _ _ (p.axis h t) hv hz hy (.inl h.zero)
    (p.reverse _ _ (h.radial _) (h.horizontal hv ht))
  obtain ⟨w,hw⟩ := h.make (-r) t
  obtain ⟨u,hu⟩ := h.make (a-r) b
  have ha : -(b*NativeCompletedScalarAlgebra.star d)*(-r)=a-r := by
    have hk := congrArg (fun z : Scalar => z*r) he
    have hl := congrArg (fun z : Scalar => z*a) hr'
    dsimp only at hk hl
    grind only
  have hb : -(b*NativeCompletedScalarAlgebra.star d)*t=b := by
    have hk := congrArg (fun z : Scalar => z*b) ht'
    dsimp only at hk
    grind only
  exact p.lines _ _ _ _ _ _ _ (.inl (h.radial _)) h₁ h₂
    (h.add_grid (p.axis h r) hw hz (by grind only) (by grind only))
    (h.scale_grid hw hu _ ha hb)
    (h.add_grid (p.axis h r) hu hx (by grind only) (by grind only))

/-- If a sum can land at the origin, no second value can be nonzero.
Use the same displacement from (a,1) twice with scale one. Its two
candidate outputs are (c,0) and (0,0). The column through (a,1) and
(c,0) would then also contain the origin. -/
theorem zeroSum (u v o z : X) (ho : Origin Q o)
    (hp : Plus Q e f u v o) (hq : Plus Q e f u v z) : Origin Q z := by
  obtain ⟨a,rfl⟩ := h.spans u hp.2.choose_spec.choose_spec.1.1
  obtain ⟨b,rfl⟩ := h.spans v hp.2.choose_spec.choose_spec.1.2.1
  obtain ⟨k,rfl⟩ := h.spans o hp.1
  obtain rfl := (h.zero_iff k).mp ho
  obtain ⟨c,rfl⟩ := h.spans z hq.1
  by_cases hc : c=0
  · exact (h.zero_iff _).mpr hc
  obtain ⟨r,hr,_⟩ := hit c hc
  let t := NativeCompletedScalarAlgebra.star (-1-a*NativeCompletedScalarAlgebra.star r)
  obtain ⟨y,hy⟩ := h.make r t
  obtain ⟨x,hx⟩ := h.make a 1
  obtain ⟨w,hw⟩ := h.make b (-1)
  have hy₁ := p.lower h hx hy (by unfold t; rw [star_involutive]; grind only)
  have hy₂ := p.lower h (p.axis h c) hy (by grind only)
  have hzero : Plus Q e f (s 1) (s (-1)) (s 0) := by
    have hm := h.add 1 (-1)
    rw [show (1+ -1 : Scalar)=0 by grind only] at hm
    exact hm
  have hz : AddPoint Q e f x w (s c) := ⟨_,_,_,_,_,_,hx,hw,hq,hzero,p.axis h c⟩
  have hu : AddPoint Q e f x w (s 0) := ⟨_,_,_,_,_,_,hx,hw,hp,hzero,p.axis h 0⟩
  exact False.elim (h.zero y (p.lines _ _ _ _ _ _ _ (.inr (h.radial c)) hy₁ hy₂ hz
    (h.scale_grid hw hw 1 (by grind only) (by grind only)) hu))

#print axioms lower
#print axioms zeroSum
end Concise.NativeIncidenceDiagram.LeanPencils
