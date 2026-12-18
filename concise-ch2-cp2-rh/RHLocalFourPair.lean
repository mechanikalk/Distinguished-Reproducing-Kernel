import RHLocalFourLine

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Double
open Concise.NativeIncidencePlane (Origin)
open Concise.ClaudeModel Concise.ClaudeModel.Fld

variable {F : Type} [Fld F] {k x y t u v : Vec F} {a b : F}
variable {H G : Vec F → Vec F → Prop}

theorem scale_motion (na : a ≠ 𝟘) :
    Contact.Motion rel (fun x y : Vec F => y = scale a x) := by
  refine ⟨fun _ => ⟨_,rfl⟩,?_,?_⟩
  · intro y
    refine ⟨scale (Fld.inv a) y,?_⟩
    change y = scale a (scale (Fld.inv a) y)
    rw [scale_mul,mulI na,scale_one]
  intro x y xy k
  change y = scale a x at xy
  cases xy
  rcases Fld.dec (h4 k k) 𝟘 with z|n
  · have all (u : Vec F) : Contact.A rel k u := .inr
      (fun ⟨t,kt,_⟩ => origin.mpr (h4_definite z) t kt)
    exact ⟨fun _ => all _,fun _ => all _⟩
  have nk : k ≠ zero4 := fun p => n ((congrArg (fun t => h4 t k) p).trans (h4_zero k))
  apply Iff.trans (axis nk)
  apply Iff.trans _ (axis nk).symm
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨_,scale_mul _ _ _⟩
  rintro ⟨b,h⟩
  refine ⟨Fld.inv a * b,?_⟩
  have back := congrArg (scale (Fld.inv a)) h
  rw [scale_mul,scale_mul,mulC (Fld.inv a) a,mulI na,scale_one] at back
  exact back

theorem paired_scale (na : a ≠ 𝟘) :
    Contact.Paired rel (fun x y : Vec F => y = scale a x)
      (fun x y : Vec F => y = scale (Fld.inv a)† x) := by
  refine ⟨scale_motion na,scale_motion (cj_ne (inv_live na)),?_⟩
  intro x y u v xu yv
  cases xu
  cases yv
  unfold rel
  rw [h4_scale_right,cjJ,h4_scale,inv_cancel (mulI na)]

/-- A common positive test on a pair identifies the two scales.
    The decision at the other end of the test is shared. -/
theorem common_scale (p : Contact.Paired rel H G)
    (xu : H x (scale a x)) (yv : H y (scale b y))
    (xt : rel x t) (yt : rel y t) : a = b := by
  have nt : t ≠ zero4 := fun eq => origin.mpr eq x (symmetric _ _ xt)
  obtain ⟨v,tv⟩ := p.2.1.1 t
  obtain ⟨c,eq⟩ := (axis nt).mp ((p.2.1.2.2 tv t).mp (.inl (fun _ => Iff.rfl)))
  cases eq
  have s : h4 (scale a x) (scale c t) = 𝟙 := (p.2.2 xu tv).mp xt
  have r : h4 (scale b y) (scale c t) = 𝟙 := (p.2.2 yv tv).mp yt
  rw [h4_scale_right,h4_scale,show h4 x t = 𝟙 from xt,mul1] at s
  rw [h4_scale_right,h4_scale,show h4 y t = 𝟙 from yt,mul1] at r
  have live : c† ≠ 𝟘 := fun z => Fld.one_ne_zero
    (s.symm.trans ((congrArg (fun d => d * a) z).trans (zero_mul a)))
  exact ClaudeModel.mul_cancel live (s.trans r.symm)

/-- If x has no common test with e, it lies on e and so has a
    common test with f. The two marks themselves share one test. -/
theorem connected (nx : x ≠ zero4) :
    (∃ t, rel e4 t ∧ rel x t) ∨ (∃ t, rel f4 t ∧ rel x t) := by
  have ne : (e4 : Vec F) ≠ zero4 := fun p => origin.mpr p _ loop
  have nf : (f4 : Vec F) ≠ zero4 := fun p => origin.mpr p _ transverse
  rcases projection_or_common ne x with ⟨a,ea⟩|test
  · right
    refine (projection_or_common nf x).resolve_left ?_
    rintro ⟨b,fb⟩
    have coeff : h4 x f4 = 𝟘 := by rw [ea,h4_scale,orthogonal,mul_zero]
    rw [fb,h4_scale,show h4 (f4 : Vec F) f4 = 𝟙 from transverse,mul1] at coeff
    exact nx (fb.trans ((congrArg (fun c => scale c f4) coeff).trans (scale_zero _)))
  exact .inl test

/-- The first leg of every paired test has a single scale on the
    entire space, including the origin. No linearity is assumed. -/
theorem paired_scalar (p : Contact.Paired rel H G) :
    ∃ a, ∀ x y, H x y → y = scale a x := by
  have ne : (e4 : Vec F) ≠ zero4 := fun q => origin.mpr q _ loop
  have nf : (f4 : Vec F) ≠ zero4 := fun q => origin.mpr q _ transverse
  have act {z u : Vec F} (nz : z ≠ zero4) (zu : H z u) : ∃ c, u = scale c z :=
    (axis nz).mp ((p.1.2.2 zu z).mp (.inl (fun _ => Iff.rfl)))
  obtain ⟨u,eu⟩ := p.1.1 e4
  obtain ⟨v,fv⟩ := p.1.1 f4
  obtain ⟨a,ea⟩ := act ne eu
  obtain ⟨b,fb⟩ := act nf fv
  cases ea
  cases fb
  have et : rel (e4 : Vec F) (add e4 f4) := by
    unfold rel
    rw [h4_add_right,orthogonal,add0]
    exact loop
  have ft : rel (f4 : Vec F) (add e4 f4) := by
    unfold rel
    rw [h4_add_right,h4_swap (e4 : Vec F) f4,orthogonal,cj0,zero_add]
    exact transverse
  have ab := common_scale p eu fv et ft
  cases ab
  refine ⟨a,?_⟩
  intro x y xy
  rcases Fld.dec (h4 x x) 𝟘 with z|n
  · have zx := h4_definite z
    have zy : Origin rel y := by
      intro t yt
      obtain ⟨s,st⟩ := p.2.1.2.1 t
      exact origin.mpr zx s ((p.2.2 xy st).mpr yt)
    rw [origin.mp zy,zx]
    exact (veq (pair_eq (mul_zero _) (mul_zero _)) (pair_eq (mul_zero _) (mul_zero _)) :
      scale a zero4 = zero4).symm
  have nx : x ≠ zero4 := fun q => n ((congrArg (fun u => h4 u x) q).trans (h4_zero x))
  obtain ⟨c,h⟩ := act nx xy
  cases h
  rcases connected nx with ⟨t,et,xt⟩|⟨t,ft,xt⟩
  · exact congrArg (fun d => scale d x) (common_scale p xy eu xt et)
  exact congrArg (fun d => scale d x) (common_scale p xy fv xt ft)

/-- Every paired test factors through the Hermitian value, and
    the nonzero scalar tests distinguish all such values. -/
theorem match_iff : Contact.Match rel x y u v ↔ h4 x y = h4 u v := by
  constructor
  · intro h
    apply scalar_test
    intro c nc
    have test := h _ _ (paired_scale nc) _ _ rfl rfl
    unfold rel at test
    rw [h4_scale,h4_scale] at test
    exact test
  intro eq A B p i j xi uj
  obtain ⟨a,act⟩ := paired_scalar p
  unfold rel
  rw [act _ _ xi,act _ _ uj,h4_scale,h4_scale,eq]

#print axioms scale_motion
#print axioms paired_scale
#print axioms common_scale
#print axioms connected
#print axioms paired_scalar
#print axioms match_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Double
