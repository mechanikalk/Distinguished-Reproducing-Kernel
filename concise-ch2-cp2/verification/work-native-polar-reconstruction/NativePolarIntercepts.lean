import NativePolarLabels

/-! Only axis tests are needed as seeds. For an off-axis column, draw
the chord through its two intercepts. Membership is proved for every
point satisfying the grid constraints, before proving the grid unique. -/
set_option genInjectivity false
set_option maxHeartbeats 2500000
namespace Concise.NativeIncidenceDiagram.AxisData
open NativeIncidencePlane (Origin Radial Grid AddPoint)
open NativeCompletedScalarAlgebra
variable {X : Type} {Q : X → X → Prop} {e f : X} {s : Scalar → X}
  {x y : X} {a b c d : Scalar}
variable (h : AxisData Q e f s)

include h in
theorem add_grid (hx : Grid Q e f (s a) (s b) x) (hy : Grid Q e f (s c) (s d) y)
    {u v : Scalar} {z : X} (hz : Grid Q e f (s u) (s v) z)
    (hu : a+c=u) (hv : b+d=v) : AddPoint Q e f x y z := by
  subst u v
  exact ⟨_,_,_,_,_,_,hx,hy,h.add _ _,h.add _ _,hz⟩

include h in
theorem scale_grid (hx : Grid Q e f (s a) (s b) x) (hy : Grid Q e f (s c) (s d) y)
    (t : Scalar) (hc : t*a=c) (hd : t*b=d) : Scale Q e f (s t) x y := by
  subst c d
  exact ⟨h.radial _,_,_,_,_,hx,h.mul _ _,h.mul _ _,hy⟩

private theorem intercept (u : Scalar) (hu : u≠0) : ∃ v, 1+v*NativeCompletedScalarAlgebra.star u=0 := by
  have hn : NativeCompletedScalarAlgebra.star u≠0 := fun hz => hu
    ((star_involutive u).symm.trans ((congrArg NativeCompletedScalarAlgebra.star hz).trans star_zero))
  have hi : (NativeCompletedScalarAlgebra.star u)⁻¹*NativeCompletedScalarAlgebra.star u=1 := NativeCauchyScalarInverse.inverse_mul_cancel _ hn
  exact ⟨-(NativeCompletedScalarAlgebra.star u)⁻¹,by grind only⟩

variable (p : Pencils Q e f)
include h p

omit p in
theorem horizontal (hx : Grid Q e f (s a) (s b) x) (hc : 1+a*NativeCompletedScalarAlgebra.star c=0) :
    Q x (s c) := (hx.2.2.1 _ (h.radial c)).mp (h.edge a c hc)

theorem between (hx : Grid Q e f (s a) (s b) x) (hy : Grid Q e f (s c) (s d) y)
    (hc : c≠0) (hd : d≠0) (he : 1+(a*NativeCompletedScalarAlgebra.star c+b*NativeCompletedScalarAlgebra.star d)=0) : Q x y := by
  obtain ⟨r,hr⟩ := intercept c hc
  obtain ⟨t,ht⟩ := intercept d hd
  have hr' : 1+c*NativeCompletedScalarAlgebra.star r=0 := by
    have hk := congrArg NativeCompletedScalarAlgebra.star hr
    rw [star_add,star_one,star_mul,star_involutive,star_zero] at hk
    grind only
  have ht' : 1+d*NativeCompletedScalarAlgebra.star t=0 := by
    have hk := congrArg NativeCompletedScalarAlgebra.star ht
    rw [star_add,star_one,star_mul,star_involutive,star_zero] at hk
    grind only
  have h₁ := p.reverse _ _ (h.radial _) (h.horizontal hy hr')
  obtain ⟨z,hz⟩ := h.make 0 t
  obtain ⟨v,hv⟩ := h.make d c
  have h₂ : Q z y := p.swap _ _ _ _ _ _ _ _ (h.axis p t) hv hz hy (.inr (.inl h.zero))
    (p.reverse _ _ (h.radial _) (h.horizontal hv ht'))
  obtain ⟨w,hw⟩ := h.make (-r) t
  obtain ⟨u,hu⟩ := h.make (a-r) b
  have ha : -(b*NativeCompletedScalarAlgebra.star d)*(-r)=a-r := by
    have hk := congrArg (fun z : Scalar => z*r) he
    have hl := congrArg (fun z : Scalar => z*a) hr
    dsimp only at hk hl
    grind only
  have hb : -(b*NativeCompletedScalarAlgebra.star d)*t=b := by
    have hk := congrArg (fun z : Scalar => z*b) ht
    dsimp only at hk
    grind only
  exact p.lines _ _ _ _ _ _ _ h₁ h₂
    (h.add_grid (h.axis p r) hw hz (by grind only) (by grind only))
    (h.scale_grid hw hu _ ha hb)
    (h.add_grid (h.axis p r) hu hx (by grind only) (by grind only))

theorem lower (hx : Grid Q e f (s a) (s b) x) (hy : Grid Q e f (s c) (s d) y)
    (he : 1+(a*NativeCompletedScalarAlgebra.star c+b*NativeCompletedScalarAlgebra.star d)=0) : Q x y := by
  by_cases hd : d=0
  · subst d
    rw [star_zero] at he
    rw [p.strip _ _ _ h.zero hy]
    exact h.horizontal hx (by grind only)
  by_cases hc : c=0
  · subst c
    rw [star_zero] at he
    obtain ⟨w,hw⟩ := h.make b a
    exact p.swap _ _ _ _ _ _ _ _ hw (h.axis p d) hx hy (.inr (.inr (.inr h.zero)))
      (h.horizontal hw (by grind only))
  exact h.between p hx hy hc hd he

#print axioms between
#print axioms lower
end Concise.NativeIncidenceDiagram.AxisData
