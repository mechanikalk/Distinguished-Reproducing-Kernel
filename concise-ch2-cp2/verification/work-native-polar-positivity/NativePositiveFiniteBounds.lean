import NativePositiveFiniteGram

/-! The signed diagram supplies the readings. On finite compact grids
the projection residual shows that both readings are nonnegative
ratios. Their sum is the unit, with endpoints detected by equality
and incidence on the row names. -/
set_option genInjectivity false
set_option maxHeartbeats 3000000
namespace Concise.NativeIncidenceDiagram.LocalBook.Three
open NativeIncidencePlane (Origin Radial Plus Times Inverse Pairing AddPoint Conjugate)
open PencilMoves (product_axis gram_axis cancel_factor)
open RowPoint (FiniteDrawing Value)
variable {X : Type} {Q : X → X → Prop} {e f i x y z v w a b c d j n t q k l u : X}
variable (h : Three Q e f i)
include h

theorem nonneg_divide (hx : PositiveRatio Q e f x) (hz : NonnegRatio Q e f z)
    (g : Times Q e f x y z) : NonnegRatio Q e f y := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨_,rinv,_,inv,_⟩ := p.right_inverse r s (h.ratio_axis hx) (h.ratio_nonzero hx)
  rcases hz with ho|hz
  · have zero : Times Q e f _ _ _ :=
      ⟨_,_,p.on_axis (h.ratio_axis hx) ho,p.on_axis (.inl rfl) ho,h.ratio_axis hx⟩
    exact .inl (cancel_factor (p.full_rays r s) (h.ratio_nonzero hx) zero g ▸ ho)
  · obtain ⟨_,mul⟩ := p.product_exists r s rinv (h.ratio_axis hz)
    have minv := p.undo r s h.no_box (h.drawing_comm inv) g mul
    obtain ⟨_,_,ha,hb,ax⟩ := hx
    obtain ⟨_,m⟩ := p.product_exists r s hb.axis rinv
    have eq := p.mul_assoc r s h.no_box ax inv m (p.times_one r ha.axis)
    exact .inr (minv.symm ▸ h.ratio_product ⟨_,_,hb,ha,eq ▸ m⟩ hz mul)

theorem gram_scaled (ab : Times Q e f a b j) (inv : Inverse Q e f j v)
    (cd : Times Q e f c d n) (nt : Times Q e f n v t)
    (bc : Times Q e f b l c) (at' : Times Q e f a t u) (nb : ¬ Origin Q b) :
    Times Q e f l d u := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  have rl : Radial Q e l := by obtain ⟨_,_,_,g,_⟩ := bc; exact g.2.1
  have rd : Radial Q e d := by obtain ⟨_,_,_,g,_⟩ := cd; exact g.2.1
  have rb : Radial Q e b := by obtain ⟨_,_,g,_⟩ := bc; exact g.1
  obtain ⟨_,jt⟩ := p.product_exists r s (product_axis ab) (product_axis nt)
  obtain ⟨_,bu⟩ := p.product_exists r s rb (product_axis at')
  obtain ⟨_,ld⟩ := p.product_exists r s rl rd
  obtain ⟨_,bv⟩ := p.product_exists r s rb (product_axis ld)
  have eq := p.undo r s h.no_box inv (h.drawing_comm nt) jt
  have eq₁ := p.mul_assoc r s h.no_box (h.drawing_comm ab) at' jt bu
  have eq₂ := p.mul_assoc r s h.no_box bc ld cd bv
  exact cancel_factor (p.full_rays r s) nb (eq₂.symm.trans (eq.trans eq₁) ▸ bv) bu ▸ ld

/-- The pairing of the residual with x reads the scalar offset w
plus the deficit k of the first diagonal. -/
theorem gram_deficit (m : Scale Q e f l y v) (a' : AddPoint Q e f v z x)
    (one : Plus Q e f e w l) (sx : SignedForm Q e f true x x a)
    (sy : SignedForm Q e f true y x d) (ld : Times Q e f l d u)
    (total : Plus Q e f u k a) :
    ∃ j, Pairing Q e f z x j ∧ Plus Q e f w k j := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,gx,qx⟩ := sx
  obtain ⟨_,gy,qy⟩ := sy
  obtain ⟨_,gv⟩ := p.pairing_exists r s v x
  obtain ⟨_,gz⟩ := p.pairing_exists r s z x
  have sv := p.gram_scale r s h.no_box m gy gv
  have ax := p.gram_add r s h.no_box a' gv gz gx
  have qv := p.left_dist r s h.no_box qy (p.times_one r m.1) sv ld
  have rw := ((p.vertical ho).mpr one).axes.2.1
  have rk := ((p.vertical ho).mpr total).axes.2.1
  obtain ⟨_,vk⟩ := p.sum_exists ho (gram_axis gv) rk
  obtain ⟨_,wk⟩ := p.sum_exists ho rw rk
  obtain ⟨_,wb⟩ := p.sum_exists ho rw vk.1
  have sum := p.regroup r s h.no_box one wb (p.regroup r s h.no_box qv vk total)
  have mid := p.regroup r s h.no_box vk (p.commute ho wk) (p.commute ho wb)
  exact ⟨_,gz,p.cancel ho (p.cancel ho sum qx ▸ mid) ax ▸ wk⟩

theorem gram_energy (m : Scale Q e f l y v) (a' : AddPoint Q e f v z x)
    (one : Plus Q e f e w l) (zx : Pairing Q e f z x j) (zy : Pairing Q e f z y w)
    (wk : Plus Q e f w k j) (ck : Conjugate Q e f k k) :
    ∃ b c, Pairing Q e f z z b ∧ NormGraph Q e f w c ∧ Plus Q e f b c k := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,cw⟩ := p.conjugate_exists r (gram_axis zy)
  obtain ⟨_,cj⟩ := p.conjugate_exists r (gram_axis zx)
  obtain ⟨_,mw⟩ := p.product_exists r s cw.1 cw.2.1
  obtain ⟨_,vz⟩ := p.pairing_exists r s v z
  obtain ⟨_,zz⟩ := p.pairing_exists r s z z
  have u := p.gram_scale r s h.no_box m (h.hermitian zy cw) vz
  have sum := p.gram_add r s h.no_box a' vz zz (h.hermitian zx cj)
  have prod := p.right_dist r s h.no_box one (p.one_times cw.2.1) mw u
  obtain ⟨_,aux⟩ := p.sum_exists ho (product_axis mw) (gram_axis zz)
  have eq := p.cancel ho (p.regroup r s h.no_box prod aux sum) ((p.conj_plus r cw ck cj).mp wk)
  exact ⟨_,_,zz,⟨_,cw,h.drawing_comm mw⟩,p.commute ho (eq ▸ aux)⟩

theorem drawn_bounds (hx : DrawnPoint Q e f i x) (hy : DrawnPoint Q e f i y)
    (g : Metric Q e f true x y q t) : NonnegRatio Q e f q ∧ NonnegRatio Q e f t := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨cq,ct,_⟩ := h.normalized g
  obtain ⟨_,⟨_,fxx,_,fyy,ab⟩,_,inv,_,fxy,_,cc,_,cd,nt,diff⟩ := g
  have pa := h.drawn_positive hx fxx
  have pb := h.drawn_positive hy fyy
  have nb := h.ratio_nonzero pb
  have dc := h.drawn_form hx hy fxy
  obtain ⟨_,jt⟩ := p.product_exists r s (product_axis ab) ct.1
  have eq := p.undo r s h.no_box inv (h.drawing_comm nt) jt
  refine ⟨?_,h.nonneg_divide (h.ratio_product pa pb ab)
    (h.drawn_norm_nonnegative dc ⟨_,cc,h.drawing_comm cd⟩) (eq.symm ▸ jt)⟩
  obtain ⟨l,hl,bc,_⟩ := p.divide s (PencilMoves.signed_axis fyy) nb (PencilMoves.signed_axis fxy)
  obtain ⟨_,at'⟩ := p.product_exists r s (PencilMoves.signed_axis fxx) ct.1
  obtain ⟨_,aq⟩ := p.product_exists r s (PencilMoves.signed_axis fxx) cq.1
  have total := p.left_dist r s h.no_box diff at' aq (p.times_one r (PencilMoves.signed_axis fxx))
  have ld := h.gram_scaled ab inv cd nt bc at' nb
  obtain ⟨v,m⟩ := p.gram_multiple r s hl y
  obtain ⟨z,a⟩ := p.point_solve r v x
  obtain ⟨w,one⟩ := p.solve ho (.inl rfl) hl
  have zy := p.gram_residual r s h.no_box m a one fxy fyy (h.drawing_comm bc)
  obtain ⟨_,zx,wk⟩ := h.gram_deficit m a one fxx (h.signed_hermitian fxy cc) ld total
  obtain ⟨_,_,zz,nw,sum⟩ := h.gram_energy m a one zx zy wk (p.fixed_product r s (h.fixed_form fxx) cq aq)
  have dl := h.drawn_division dc (h.drawn_form hy hy fyy) nb (h.drawing_comm bc)
  have dw := h.drawn_difference dl ⟨.one,rfl⟩ one
  have dz := h.drawn_residual hx (h.drawn_scale dl hy m) a
  exact h.nonneg_divide pa
    (h.nonneg_sum (h.drawn_diagonal dz zz) (h.drawn_norm_nonnegative dw nw) sum) aq

theorem strict_iff (hz : NonnegRatio Q e f z) :
    PositiveRatio Q e f z ↔ ¬ Origin Q z :=
  ⟨fun pos => h.ratio_nonzero pos,fun hn => hz.resolve_left hn⟩

variable {a' b' : RowPoint Q e}

theorem finite_row_bounds (ha : FiniteDrawing f i a') (hb : FiniteDrawing f i b')
    (g : Value f true a' b' q t) :
    NonnegRatio Q e f q ∧ NonnegRatio Q e f t ∧ Plus Q e f q t e ∧
    (PositiveRatio Q e f q ↔ a' ≠ b') ∧ (PositiveRatio Q e f t ↔ ¬ RowPoint.Edge f a' b') := by
  obtain ⟨x,gx⟩ := h.row_onto a'
  obtain ⟨y,gy⟩ := h.row_onto b'
  have m := (h.row_value gx gy).mp g
  obtain ⟨nq,nt⟩ := h.drawn_bounds ((h.drawn_row_iff gx).mp ha) ((h.drawn_row_iff gy).mp hb) m
  have eq := h.finite_row_quadrance ha hb ⟨_,g⟩
  have hit := (h.incident x y t ⟨_,m⟩).trans (h.row_edge gx gy).symm
  exact ⟨nq,nt,(h.normalized m).2.2,(h.strict_iff nq).trans
    ⟨fun hn hu => hn (eq.mpr hu),fun hn hu => hn (eq.mp hu)⟩,
    (h.strict_iff nt).trans ⟨fun hn hu => hn (hit.mpr hu),fun hn hu => hn (hit.mp hu)⟩⟩

#print axioms nonneg_divide
#print axioms gram_scaled
#print axioms gram_deficit
#print axioms gram_energy
#print axioms drawn_bounds
#print axioms strict_iff
#print axioms finite_row_bounds
end Concise.NativeIncidenceDiagram.LocalBook.Three
