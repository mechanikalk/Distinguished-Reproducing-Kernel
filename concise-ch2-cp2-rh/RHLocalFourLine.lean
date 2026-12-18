import RHLocalFour

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Double
open Concise.NativeIncidencePlane (Origin)
open Concise.ClaudeModel Concise.ClaudeModel.Fld

variable {F : Type} [Fld F] {k x y t u v : Vec F} {a b : F}

/-- The zero row is the only one with no test. -/
theorem exists_contact (nx : x ≠ zero4) : ∃ y, rel x y := by
  have live : h4 x x ≠ 𝟘 := fun z => nx (h4_definite z)
  refine ⟨scale (Fld.inv (h4 x x))† x,?_⟩
  unfold rel
  rw [h4_scale_right,cjJ,mulC,mulI live]

theorem origin : Origin rel x ↔ x = zero4 := by
  constructor
  · intro z
    rcases Fld.dec (h4 x x) 𝟘 with h|n
    · exact h4_definite h
    have nx : x ≠ zero4 := fun p => n ((congrArg (fun z => h4 z x) p).trans (h4_zero x))
    obtain ⟨y,r⟩ := exists_contact nx
    exact (z y r).elim
  rintro rfl y hit
  exact Fld.one_ne_zero ((show h4 zero4 y = 𝟙 from hit).symm.trans (h4_zero y))

theorem inv_live (na : a ≠ 𝟘) : Fld.inv a ≠ 𝟘 := fun p =>
  Fld.one_ne_zero ((mulI na).symm.trans ((congrArg (fun c => a*c) p).trans (Fld.mul_zero a)))

/-- Testing all nonzero multiples at exactly one distinguishes
    values even when one is zero. -/
theorem scalar_test (tests : ∀ c : F, c ≠ 𝟘 → (c * a = 𝟙 ↔ c * b = 𝟙)) : a = b := by
  rcases Fld.dec a 𝟘 with za|na
  · rcases Fld.dec b 𝟘 with zb|nb
    · exact za.trans zb.symm
    have i := (mulC _ _).trans (mulI nb)
    exact ClaudeModel.mul_cancel (inv_live nb) (((tests _ (inv_live nb)).mpr i).trans i.symm)
  have i := (mulC _ _).trans (mulI na)
  exact ClaudeModel.mul_cancel (inv_live na) (i.trans ((tests _ (inv_live na)).mp i).symm)

theorem equal_of_difference
    (p : h4 x (add x (scale (-𝟙) y)) = h4 y (add x (scale (-𝟙) y))) : x = y := by
  let d := add x (scale (-𝟙) y)
  have z : d = zero4 := by
    apply h4_definite
    change h4 (add x (scale (-𝟙) y)) d = 𝟘
    rw [h4_add,h4_scale]
    change h4 x d = h4 y d at p
    rw [p,neg_mul,one_mul,addN]
  have subPt (a b : Pt F) : ad (ad a (sm (-𝟙) b)) b = a := by
    apply pair_eq <;> fring [ad,sm]
  have basePt (b : Pt F) : ad po b = b := by
    apply pair_eq <;> fring [ad,po]
  have sub : add d y = x := veq (subPt x.1 y.1) (subPt x.2 y.2)
  have base : add zero4 y = y := veq (basePt y.1) (basePt y.2)
  exact sub.symm.trans ((congrArg (fun u => add u y) z).trans base)

theorem row_iff : Contact.Row rel x y ↔ x = y := by
  refine ⟨?_,fun eq => by cases eq; exact fun _ => Iff.rfl⟩
  intro row
  apply equal_of_difference
  apply scalar_test
  intro c _
  have test := row (scale c† (add x (scale (-𝟙) y)))
  unfold rel at test
  rw [h4_scale_right,h4_scale_right,cjJ] at test
  exact test

/-- Project onto k, then adjust one contact of k by the residual.
    Either the residual vanishes or this produces a common contact. -/
theorem projection_or_common (nk : k ≠ zero4) (x : Vec F) :
    (∃ a, x = scale a k) ∨ ∃ t, rel k t ∧ rel x t := by
  have live : h4 k k ≠ 𝟘 := fun z => nk (h4_definite z)
  let a := h4 x k * Fld.inv (h4 k k)
  let d := add x (scale (-𝟙) (scale a k))
  have level : a * h4 k k = h4 x k :=
    (mulA _ _ _).trans ((congrArg (fun c => h4 x k * c)
      ((mulC _ _).trans (mulI live))).trans (mul1 _))
  have dk : h4 d k = 𝟘 := by
    change h4 (add x (scale (-𝟙) (scale a k))) k = 𝟘
    rw [h4_add,h4_scale,h4_scale,level,neg_mul,one_mul,addN]
  have kd : h4 k d = 𝟘 := (h4_swap d k).trans ((congrArg Fld.conj dk).trans cj0)
  rcases Fld.dec (h4 x d) 𝟘 with zd|nd
  · left
    refine ⟨a,equal_of_difference ?_⟩
    change h4 x d = h4 (scale a k) d
    rw [h4_scale,kd,mul_zero,zd]
  obtain ⟨t,kt⟩ := exists_contact nk
  let c := Fld.inv (h4 x d) * (𝟙 + -(h4 x t))
  have cd : c * h4 x d = 𝟙 + -(h4 x t) :=
    (mulC _ _).trans (inv_cancel ((mulC _ _).trans (mulI nd)) _)
  right
  refine ⟨add t (scale c† d),?_,?_⟩
  · unfold rel
    rw [h4_add_right,h4_scale_right,kd,mul_zero,add0]
    exact kt
  unfold rel
  rw [h4_add_right,h4_scale_right,cjJ,cd]
  fring

theorem axis (nk : k ≠ zero4) : Contact.A rel k x ↔ ∃ a, x = scale a k := by
  constructor
  · rintro (same|apart)
    · exact ⟨𝟙,(row_iff.mp same).trans (scale_one k).symm⟩
    exact (projection_or_common nk x).resolve_right apart
  rintro ⟨a,rfl⟩
  rcases Fld.dec a 𝟙 with h|n
  · exact .inl (row_iff.mpr ((congrArg (fun b => scale b k) h).trans (scale_one k)))
  right
  rintro ⟨t,kt,xt⟩
  have eq : h4 (scale a k) t = a := by
    rw [h4_scale,show h4 k t = 𝟙 from kt,mul1]
  exact n (eq.symm.trans xt)

theorem agreement (nk : k ≠ zero4) :
    Contact.Agree rel k x y ↔ h4 x k = h4 y k := by
  constructor
  · intro h
    apply scalar_test
    intro c _
    have test := h (scale c† k) ((axis nk).mpr ⟨_,rfl⟩)
    unfold rel at test
    rw [h4_scale_right,h4_scale_right,cjJ] at test
    exact test
  intro h t kt
  obtain ⟨a,rfl⟩ := (axis nk).mp kt
  unfold rel
  rw [h4_scale_right,h4_scale_right,h]

#print axioms exists_contact
#print axioms origin
#print axioms inv_live
#print axioms scalar_test
#print axioms equal_of_difference
#print axioms row_iff
#print axioms projection_or_common
#print axioms axis
#print axioms agreement
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Double
