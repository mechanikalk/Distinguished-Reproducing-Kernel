import NativeReplayOutputLanguage

/-! A bounded sequence of moves takes any ordered pair to the first
radial with the second input fixed at the unit. This also works at
the origin and for perpendicular pairs. -/
set_option genInjectivity false
set_option maxHeartbeats 3000000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (ChartMap Same Origin)
open NativeCompletedScalarAlgebra
variable {X : Type} {Q : X → X → Prop} {k : X → X → X} (C : ChartMap Q)

theorem slide_iff (a b c d u v : Scalar) :
    (Origin Q (C.xy u v) ∨ Same Q (C.xy u v) (C.xy a b) (C.xy c d)) ↔
      a*star u+b*star v=c*star u+d*star v := by
  by_cases h : star u≠0 ∨ star v≠0
  · rw [C.same _ _ _ _ _ _ h,C.origin,ChartMap.axisPoint,C.xy_iff]
    exact ⟨fun r => r.resolve_left (fun ⟨hu,hv⟩ => by
      rw [hu,hv,star_zero] at h; exact h.elim (· rfl) (· rfl)),Or.inr⟩
  · have hu : star u=0 := Classical.byContradiction (fun hn => h (.inl hn))
    have hv : star v=0 := Classical.byContradiction (fun hn => h (.inr hn))
    rw [hu,hv]
    constructor
    · intro _
      grind only
    · intro _
      left
      rw [C.origin,ChartMap.axisPoint,C.xy_iff]
      exact ⟨(star_involutive u).symm.trans ((congrArg star hu).trans star_zero),
        (star_involutive v).symm.trans ((congrArg star hv).trans star_zero)⟩

private theorem slide_left (h : Slides Q k) (a b c d u v : Scalar)
    (he : a*star u+b*star v=c*star u+d*star v) :
    k (C.xy a b) (C.xy u v)=k (C.xy c d) (C.xy u v) :=
  (h _ _ _ ((slide_iff C _ _ _ _ _ _).mpr he)).1

private theorem slide_right (h : Slides Q k) (a b c d u v : Scalar)
    (he : u*star a+v*star b=u*star c+v*star d) :
    k (C.xy u v) (C.xy a b)=k (C.xy u v) (C.xy c d) := by
  have ht := congrArg star he
  rw [star_add,star_mul,star_mul,star_add,star_mul,star_mul,star_involutive,
    star_involutive,star_involutive,star_involutive] at ht
  exact (h _ _ _ ((slide_iff C _ _ _ _ _ _).mpr (by grind only))).2

theorem Slides.reduce (h : Slides Q k) (a b c d : Scalar) :
    k (C.xy a b) (C.xy c d)=k (C.axisPoint (a*star c+b*star d)) C.E := by
  let t := a*star c+b*star d
  have last (q : Scalar) : k (C.xy t q) C.E=k (C.axisPoint t) C.E :=
    slide_left C h t q t 0 1 0 (by rw [star_zero]; grind only)
  by_cases hc : star c=0
  · exact (slide_left C h a b t b c d (by unfold t; grind only)).trans
      ((slide_right C h c d 1 0 t b (by rw [star_one,star_zero]; unfold t; grind only)).trans
        (last b))
  let r := (t-star d)*(star c)⁻¹
  have hr : r*star c+1*star d=t := by
    have hi : (star c)⁻¹*star c=1 := NativeCauchyScalarInverse.inverse_mul_cancel _ hc
    unfold r
    grind only
  calc
    _ = k (C.xy r 1) (C.xy c d) := slide_left C h _ _ _ _ _ _ hr.symm
    _ = k (C.xy r 1) (C.xy 0 (star t)) :=
      slide_right C h _ _ _ _ _ _ (by rw [star_zero,star_involutive]; grind only)
    _ = k (C.xy t 1) (C.xy 0 (star t)) :=
      slide_left C h _ _ _ _ _ _ (by rw [star_zero]; grind only)
    _ = k (C.xy t 1) C.E :=
      slide_right C h 0 (star t) 1 0 t 1 (by rw [star_zero,star_involutive,star_one]; grind only)
    _ = _ := last 1

theorem slides_of_pairing (g : Scalar → X)
    (h : ∀ a b c d, k (C.xy a b) (C.xy c d)=g (a*star c+b*star d)) : Slides Q k := by
  intro z x y he
  obtain ⟨u,v,rfl⟩ := C.exists_xy z
  obtain ⟨a,b,rfl⟩ := C.exists_xy x
  obtain ⟨c,d,rfl⟩ := C.exists_xy y
  have hr := (slide_iff C _ _ _ _ _ _).mp he
  have ht := congrArg star hr
  rw [star_add,star_mul,star_mul,star_add,star_mul,star_mul,star_involutive,star_involutive] at ht
  rw [h,h,h,h,hr]
  exact ⟨rfl,congrArg g (by grind only)⟩

#print axioms slide_iff
#print axioms Slides.reduce
#print axioms slides_of_pairing
end Concise.NativeIncidenceDiagram
