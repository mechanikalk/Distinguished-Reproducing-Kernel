import GrowthTransfer

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.FieldModel.PhaseGrowth
open ClaudeModel ClaudeModel.Fld ClaudeModel.CycleForms ClaudeModel.RingFast
variable {F : Type} [Fld F] {x y : Pt F}

theorem ray_tables {a b u v : Pt F} (eq : h a b = h u v) :
    compactPoint a b = compactPoint u v ∧ negPoint a b = negPoint u v := by
  constructor
  · unfold compactPoint
    rw [eq]
  unfold negPoint kkMinus
  rw [hyperbolic_chart,hyperbolic_chart,eq]

/-- Conjugate both kinds of table symmetry by a change of orthonormal frame. -/
theorem ray_transfer (st : StableAt compactPoint negPoint x y)
    (r s : Pt F → Pt F) (left : ∀ z, s (r z) = z) (right : ∀ z, r (s z) = z)
    (iso : ∀ a b, h (r a) (r b) = h a b) :
    StableAt compactPoint negPoint (r x) (r y) := by
  intro g onto gx pair
  let f := fun z => s (g (r z))
  have onto' (z : Pt F) : ∃ w, f w = z := by
    obtain ⟨w,hw⟩ := onto (r z)
    exact ⟨s w,by unfold f; rw [right,hw,left]⟩
  have fx : f x = x := by unfold f; rw [gx,left]
  have carry {a b u v : Pt F}
      (p : compactPoint (g (r a)) (g (r b)) = compactPoint (r u) (r v) ∧
           negPoint (g (r a)) (g (r b)) = negPoint (r u) (r v)) :
      compactPoint (f a) (f b) = compactPoint u v ∧ negPoint (f a) (f b) = negPoint u v := by
    have q := ray_tables (iso (f a) (f b))
    unfold f at q
    rw [right,right] at q
    have t := ray_tables (iso u v)
    exact ⟨q.1.symm.trans (p.1.trans t.1),q.2.symm.trans (p.2.trans t.2)⟩
  have fy : f y = y := by
    apply st f onto' fx
    rcases pair with p|p
    · exact .inl fun a b => carry (p (r a) (r b))
    exact .inr fun a b => carry (p (r a) (r b))
  exact (right (g (r y))).symm.trans (congrArg r fy)

theorem ray_origin (st : StableAt compactPoint negPoint po y) : y = po := by
  let g := fun z : Pt F => (-z.1,-z.2)
  have fy := st g (fun z => ⟨g z,pair_eq (neg_neg _) (neg_neg _)⟩)
    (pair_eq neg_zero neg_zero) (.inl fun a b => ray_tables (by dsimp only [h,g]; fring))
  have vanish {a : F} (eq : -a = a) : a = 𝟘 := by
    apply mul_cancel two_ne
    calc
      _ = a + a := by fring [two]
      _ = _ := by rw [mul_zero]; exact (congrArg (fun t => t+a) eq.symm).trans (neg_add _)
  exact pair_eq (vanish (congrArg Prod.fst fy)) (vanish (congrArg Prod.snd fy))

/-- Rotate a nonzero input onto the first axis. Its norm is represented
    by a scalar, which need not itself be fixed under conjugation. -/
theorem stable_scalar (st : StableAt compactPoint negPoint x y) :
    ∃ a : F, a†=a ∧ y=sm a x := by
  rcases decP x po with eq|nz
  · rw [eq] at st ⊢
    exact ⟨𝟙,cj1,(ray_origin st).trans (pair_eq (one_mul _).symm (one_mul _).symm)⟩
  obtain ⟨t,ht⟩ := norm_witness x
  have nt : t ≠ 𝟘 := fun p => norm_ne nz (by rw [← ht,p,zero_mul])
  let u := Fld.inv t
  have hu : t*u = 𝟙 := mulI nt
  have hv : t†*u† = 𝟙 := by rw [← cjM,hu,cj1]
  have one : h x x * (u * u†) = 𝟙 := by
    rw [← ht,show t*t†*(u*u†) = t*u*(t†*u†) by fring,hu,hv,mul1]
  let r := rot x u u†
  let s := rotInv x u u†
  have iso (a b : Pt F) : h (r a) (r b) = h a b := by
    unfold r
    rw [rot_unitary x a b rfl (cjJ u),one,mul1]
  have right (z : Pt F) : r (s z) = z := by
    calc
      _ = sm (h x x * (u*u†)) z := by
        unfold r s
        exact Prod.ext (by fring [rot,rotInv,sm,h]) (by fring [rot,rotInv,sm,h])
      _ = z := by rw [one]; exact pair_eq (one_mul _) (one_mul _)
  have left (z : Pt F) : s (r z) = z := by
    apply equality_of_gram
    · rw [← iso (s (r z)) (s (r z)),right,iso]
    rw [← iso (s (r z)) z,right,iso]
  have axis : r x = (t,𝟘) := by
    refine pair_eq ?_ ?_
    · change h x x * u† = t
      rw [← ht,mulA,hv,mul1]
    change (x.1*x.2 + -(x.2*x.1))*u = 𝟘
    fring
  have moved := ray_transfer st r s left right iso
  rw [axis] at moved
  obtain ⟨a,fa,ay⟩ := axial_stable nt moved
  rw [← axis] at ay
  have lin : sm a (r x) = r (sm a x) := by
    unfold r
    exact Prod.ext (by fring [sm,rot]) (by fring [sm,rot])
  exact ⟨a,fa,(left y).symm.trans ((congrArg s (ay.trans lin)).trans (left _))⟩

theorem ray_iff : StableAt compactPoint negPoint x y ↔ ∃ a : F, a†=a ∧ y=sm a x := by
  refine ⟨stable_scalar,?_⟩
  rintro ⟨a,fa,rfl⟩
  exact fixed_scale fa x

#print axioms ray_tables
#print axioms ray_transfer
#print axioms ray_origin
#print axioms stable_scalar
#print axioms ray_iff
end Concise.FieldModel.PhaseGrowth
