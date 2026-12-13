import NativePositiveGramLinearity
import NativePositiveNull
import NativePositiveMetric

/-! A vanishing compact quadrance forces an isotropic residual
of the two affine lifts. Writing x = t·y + z and t = e + w, the
residual has squared length P(z,z) + N(w). No point representative,
sequence of products or division function is selected. -/
set_option genInjectivity false
set_option maxHeartbeats 3000000
namespace Concise.NativeIncidenceDiagram.LocalBook.Three
open NativeIncidencePlane (Origin Radial AddPoint Pairing Conjugate Plus Times)
open PencilMoves (signed_axis product_axis gram_axis cancel_factor)
variable {X : Type} {Q : X → X → Prop} {e f i x y z t v w a b c d j q : X}
variable (h : Three Q e f i)
include h

/-- The two equations for the projection coefficient use the
nonzero second diagonal and equality of the Gram products. -/
theorem gram_ratios (fyy : SignedForm Q e f true y y b) (fxy : SignedForm Q e f true x y c)
    (cc : Conjugate Q e f c d) (ab : Times Q e f a b j) (cd : Times Q e f c d j)
    (nb : ¬ Origin Q b) :
    ∃ t, Radial Q e t ∧ Times Q e f t b c ∧ Times Q e f t d a := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨u,ru,bu,_⟩ := p.divide s (signed_axis fyy) nb (signed_axis fxy)
  obtain ⟨_,ud⟩ := p.product_exists r s ru cc.2.1
  obtain ⟨_,bw⟩ := p.product_exists r s (signed_axis fyy) (product_axis ud)
  have eq := p.mul_assoc r s h.no_box bu ud cd bw
  have ba := h.drawing_comm ab
  exact ⟨u,ru,h.drawing_comm bu,cancel_factor (p.full_rays r s) nb (eq.symm ▸ bw) ba ▸ ud⟩

/-- Both tests on z read w. After reflection and subtraction,
the diagonal pairing of z is the opposite of the norm of w. -/
theorem gram_residual_zero (m : Scale Q e f t y v) (a : AddPoint Q e f v z x)
    (one : Plus Q e f e w t) (zx : Pairing Q e f z x w) (zy : Pairing Q e f z y w) :
    ∃ b c o, Pairing Q e f z z b ∧ NormGraph Q e f w c ∧ Plus Q e f b c o ∧ Origin Q o := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨o,ho⟩ := r.origin
  obtain ⟨_,cw⟩ := p.conjugate_exists r (gram_axis zx)
  obtain ⟨_,mw⟩ := p.product_exists r s cw.1 cw.2.1
  obtain ⟨_,vz⟩ := p.pairing_exists r s v z
  obtain ⟨_,zz⟩ := p.pairing_exists r s z z
  have xz := h.hermitian zx cw
  have yz := h.hermitian zy cw
  have u := p.gram_scale r s h.no_box m yz vz
  have sum := p.gram_add r s h.no_box a vz zz xz
  have prod := p.right_dist r s h.no_box one (p.one_times cw.2.1) mw u
  obtain ⟨_,aux⟩ := p.sum_exists ho (product_axis mw) (gram_axis zz)
  have eq := p.cancel ho (p.regroup r s h.no_box prod aux sum) (p.plus_zero cw.2.1 ho)
  exact ⟨_,_,o,zz,⟨_,cw,h.drawing_comm mw⟩,p.commute ho (eq ▸ aux),ho⟩

private theorem residual_trivial (clean : ∀ u, ¬ Q u u)
    (zz : Pairing Q e f z z b) (nw : NormGraph Q e f w c)
    (sum : Plus Q e f b c d) (ho : Origin Q d) : Origin Q z ∧ Origin Q w := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨_,_,_,_,_,_,_,_,g,k,ca,cb,ma,mb,s⟩ := zz
  obtain ⟨rfl,rfl⟩ := p.point_labels r g k
  obtain ⟨za,zb,zw⟩ := h.three_norm_zero clean ⟨_,ca,h.drawing_comm ma⟩
    ⟨_,cb,h.drawing_comm mb⟩ nw s sum ho
  exact ⟨(p.grid.strip _ _ _ zb g).symm ▸ za,zw⟩

theorem gram_projected_row (m : Scale Q e f t y v) (a : AddPoint Q e f v z x)
    (one : Plus Q e f e w t) (hz : Origin Q z) (hw : Origin Q w) : SameRow Q x y := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  have te := p.single hw one (p.plus_zero (.inl rfl) hw)
  obtain ⟨_,_,_,_,_,gy,ma,mb,gv⟩ := (show Scale Q e f e y v from te ▸ m)
  obtain rfl := (p.full_rays r s).single (p.one_times gy.1) ma
  obtain rfl := (p.full_rays r s).single (p.one_times gy.2.1) mb
  have vr := (p.row_labels r s h.no_box gv gy).mpr ⟨rfl,rfl⟩
  have xv := p.sum_not_distinct r s h.no_box a (p.point_comm r (p.point_zero hz v))
  exact fun k => (p.same_tests r s h.no_box xv k).1.trans (vr k)

theorem row_of_quadrance_zero (clean : ∀ u, ¬ Q u u) (hq : Quadrance Q e f true x y q)
    (hz : Origin Q q) : SameRow Q x y := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  have copy := hq
  obtain ⟨_,_,⟨_,fxx,_,fyy,ab⟩,_,inv,_,fxy,_,cc,_,cd,_⟩ := copy
  have eq := (h.gram_equal ⟨_,fxx,_,fyy,ab⟩ fxy cc cd hq).mp hz
  have nb := (p.factors_nonzero r s ab (p.factors_nonzero r s inv (p.unit_from_reflection r)).1).2
  obtain ⟨t,ht,bc,da⟩ := h.gram_ratios fyy fxy cc ab (eq ▸ cd) nb
  obtain ⟨v,m⟩ := p.gram_multiple r s ht y
  obtain ⟨z,a⟩ := p.point_solve r v x
  obtain ⟨w,one⟩ := p.solve hz (.inl rfl) ht
  have zx := p.gram_residual r s h.no_box m a one fxx (h.signed_hermitian fxy cc) da
  have zy := p.gram_residual r s h.no_box m a one fxy fyy bc
  obtain ⟨_,_,_,zz,nw,sum,ho⟩ := h.gram_residual_zero m a one zx zy
  obtain ⟨oz,ow⟩ := h.residual_trivial clean zz nw sum ho
  exact h.gram_projected_row m a one oz ow

theorem quadrance_row (clean : ∀ u, ¬ Q u u) (hq : Quadrance Q e f true x y q) :
    Origin Q q ↔ SameRow Q x y :=
  ⟨h.row_of_quadrance_zero clean hq,h.zero_of_row hq⟩

theorem metric_iff_clean_stable :
    MetricLaws Q e f ↔ (∀ u, ¬ Q u u) ∧ StableEquality X := by
  refine ⟨fun g => ⟨h.no_loop_of_compact g.compact,h.stable_of_metric g⟩,?_⟩
  rintro ⟨clean,stable⟩
  apply h.mixed_metric.complete (fun _ _ => h.definite_of_no_loop clean) (h.compact_of_no_loop clean)
  intro a b c hc
  refine ⟨fun hz => stable a b ?_,fun eq => h.zero_of_agreement hc (fun ne => ne eq)⟩
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨_,_,ga⟩ := p.grid.cover a
  obtain ⟨_,_,gb⟩ := p.grid.cover b
  obtain ⟨rfl,rfl⟩ := (p.row_labels r s h.no_box ga gb).mp (h.row_of_quadrance_zero clean hc hz)
  exact p.grid_not_distinct r s h.no_box ga gb

#print axioms gram_ratios
#print axioms gram_residual_zero
#print axioms residual_trivial
#print axioms gram_projected_row
#print axioms row_of_quadrance_zero
#print axioms quadrance_row
#print axioms metric_iff_clean_stable
end Concise.NativeIncidenceDiagram.LocalBook.Three
