import SliceBase

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.AngularRead
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
open Design
variable {F : Type} [Fld F]

/-- The first two homogeneous readings change by the same factor. -/
theorem slice_coordinates (v : P3 F) (nz : first v ≠ 𝟘) :
    let t := (rotate v).1
    let w := rotate (up (normalize (rotate v)))
    t*w.1 = v.1 ∧ t*w.2.1 = v.2.1 := by
  have h (y : P3 F) :
      (rotate v).1 * hh (rotate (up (normalize (rotate v)))) y = hh v y := by
    rw [← rotate_hh (rotate (up (normalize (rotate v)))) y,rotate_rotate,
        ← scale_left (rotate v) (rotate y) (moved v nz),rotate_hh]
  have a (x : P3 F) : hh x (𝟙,𝟘,𝟘) = x.1 := by xring [hh]
  have b (x : P3 F) : hh x (𝟘,𝟙,𝟘) = x.2.1 := by xring [hh]
  have p := h (𝟙,𝟘,𝟘)
  have q := h (𝟘,𝟙,𝟘)
  rw [a,a] at p
  rw [b,b] at q
  exact ⟨p,q⟩

/-- Undo the change of chart on an arbitrary reading, including the
    zero-weight nodes where the ratio need not be defined geometrically. -/
theorem slice_pull (f : F → F) (v : P3 F) (nz : first v ≠ 𝟘) :
    let x := normalize (rotate v)
    cu (rotate v).1 * (cu (rotate v).1)† *
      (sliceWeight x * (sliceWeight x)† * f (sliceRatio x)) =
      v.1*v.1*v.2.1 * (v.1*v.1*v.2.1)† * f (Fld.inv v.1 * v.2.1) := by
  intro x
  obtain ⟨p,q⟩ := slice_coordinates v nz
  let t := (rotate v).1
  let w := rotate (up x)
  change t*w.1 = v.1 at p
  change t*w.2.1 = v.2.1 at q
  have weight : cu t * sliceWeight x = v.1*v.1*v.2.1 := by
    change cu t * (w.1*w.1*w.2.1) = _
    rw [← p,← q]
    xring [cu]
  refine Eq.trans (b:=(cu t * sliceWeight x) * (cu t * sliceWeight x)† * f (sliceRatio x)) ?_ ?_
  · change cu t * (cu t)† * _ = _
    xring
  rw [weight]
  rcases Fld.dec v.1 𝟘 with e|ne
  · rw [e]
    xring
  have nw : w.1 ≠ 𝟘 := fun e => ne (p.symm.trans ((congrArg (fun z => t*z) e).trans (mul_zero _)))
  have ratio : sliceRatio x = Fld.inv v.1 * v.2.1 := by
    apply mul_cancel ne
    change v.1 * (Fld.inv w.1 * w.2.1) = _
    rw [← mulA _ (Fld.inv v.1),mulI ne,one_mul,← p,mulA,← mulA w.1,mulI nw,one_mul,q]
  rw [ratio]

/-- The two occupied strata contribute equally, with coefficients 1/24
    and 4/96 before multiplying the chart sum by twelve. -/
theorem slice_factor (M : (P3 F → F) → F) (g : P3 F → F) (B : F)
    (value : M g = Fld.inv two * (Fld.inv two)† * B +
       Fld.inv two * (Fld.inv two)† * (Fld.inv two * (Fld.inv two)† * (four*B))) :
    two*six * D6 (fsc (Fld.inv six) M) g = B := by
  have h := mulI (two_ne (F:=F))
  have k := mulI (six_ne (F:=F))
  have half := self_conj_inv (by xring [two]) h
  have sixth := self_conj_inv (by xring [six,two,three]) k
  have norm : two * M g = B := by
    rw [value,half]
    refine Eq.trans (b:=Fld.inv two * ((two*Fld.inv two) * B +
      (two*Fld.inv two) * (two*Fld.inv two) * (two*Fld.inv two) * B)) ?_ ?_
    · xring [four]
    rw [h,one_mul,one_mul,one_mul,one_mul]
    refine Eq.trans (b:=two*Fld.inv two*B) ?_ ?_
    · xring [two]
    rw [h,one_mul]
  unfold D6 fad fsc
  rw [sixth]
  refine Eq.trans (b:=(six*Fld.inv six) * (six*Fld.inv six) * (two*M g)) ?_ ?_
  · xring [six,two,three]
  rw [k,one_mul,one_mul,norm]

/-- The same homogeneous reading applies to both existing designs. -/
theorem slice_strata (f : F → F) :
    let g := fun v : P3 F =>
      v.1*v.1*v.2.1 * (v.1*v.1*v.2.1)† * f (Fld.inv v.1 * v.2.1)
    E1 g = 𝟘 ∧ (∀ y : F, g (𝟙,𝟘,y) = 𝟘) ∧ (∀ y : F, g (𝟘,𝟙,y) = 𝟘) ∧
    ∀ x y : F, x*x† = 𝟙 → g (𝟙,x,y) = f x := by
  intro g
  refine ⟨?_,?_,?_,?_⟩
  · unfold g
    xring [E1,fad,fpt]
  · intro y
    unfold g
    xring
  · intro y
    unfold g
    xring
  intro x y u
  have k : Fld.inv (𝟙 : F) = 𝟙 :=
    (one_mul _).symm.trans (mulI Fld.one_ne_zero)
  change 𝟙*𝟙*x * (𝟙*𝟙*x)† * f (Fld.inv 𝟙 * x) = _
  rw [k,one_mul,one_mul,u,one_mul]

#print axioms slice_coordinates
#print axioms slice_pull
#print axioms slice_factor
#print axioms slice_strata
end Concise.FieldModel.AngularRead
