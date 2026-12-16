import ReturnTriangleBase


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.ClaudeModel Concise.ClaudeModel.Fld

variable {B₀ : Type} [Fld B₀]

/-- Half of the field unit has the same value under the involution. -/
theorem tg_ex_half :
    ∃ r : B₀, r ≠ 𝟘 ∧ r† = r ∧ r+r = 𝟙 := by
  let r : B₀ := Fld.inv two
  have h : two * r = 𝟙 := mulI two_ne
  have d : r+r = 𝟙 := Eq.trans (by fring [two]) h
  have n : r ≠ 𝟘 := fun z => Fld.one_ne_zero (h.symm.trans (by rw [z,mul_zero]))
  exact ⟨r,n,self_conj_inv (by fring [two]) h,d⟩

theorem tg_ex_norm (x y : B₀) (nx : x ≠ 𝟘) :
    ∃ v : B₀, v ≠ 𝟘 ∧ x*x† + y*y† = v*v† := by
  obtain ⟨v,h⟩ := Fld.pyth x y
  refine ⟨v,?_,h.symm⟩
  intro z
  have eq : x*x† + y*y† = 𝟘 := h.symm.trans (by subst v; exact zero_mul _)
  exact nx (Fld.aniso x y eq).1

/-- Both signed diagonal forms are represented by nonzero norms.
    For the minus sign, the remaining three quarters are sums of squares. -/
theorem tg_ex_inside (r : B₀) (nr : r ≠ 𝟘) (d : r+r = 𝟙) (s : Bool) :
    ∃ v : B₀, v ≠ 𝟘 ∧ tg_form s (r,𝟘) (r,𝟘) = v*v† := by
  cases s with
  | true =>
    obtain ⟨v,nv,hv⟩ := tg_ex_norm r 𝟙 nr
    refine ⟨v,nv,Eq.trans ?_ hv⟩
    change 𝟙 + (r*r† + 𝟘*𝟘†) = _
    fring
  | false =>
    obtain ⟨u,_,hu⟩ := tg_ex_norm r r nr
    obtain ⟨v,nv,hv⟩ := tg_ex_norm r u nr
    refine ⟨v,nv,Eq.trans ?_ hv⟩
    change 𝟙 + -(r*r† + 𝟘*𝟘†) = _
    calc
      _ = (r+r)*(r+r)† + -(r*r†) := by rw [d]; fring
      _ = _ := by rw [← hu]; fring

/-- Put d = r³ and solve a(d−i) = r. The point (a,ad) has the
    desired radius, and its minus pairing with (r,0) has unit norm.
    This avoids expanding the rational denominator of the coordinates. -/
theorem tg_ex_point (i : B₀) (sk : i† = -i) (sq : i*i = -𝟙)
    (r : B₀) (nr : r ≠ 𝟘) (hr : r†=r) (half : r+r=𝟙) :
    ∃ a b : B₀, a ≠ 𝟘 ∧ b ≠ 𝟘 ∧ a*a† + b*b† = r*r† ∧
      (𝟙 + -(r*a†)) * (𝟙 + -(r*a†))† = 𝟙 := by
  let d := r*r*r
  have nd : d ≠ 𝟘 := mul_ne (mul_ne nr nr) nr
  have hd : d† = d := by unfold d; rw [cjM,cjM,hr]
  have dd : d+d = r*r := by
    change r*r*r + r*r*r = r*r
    rw [← mulD,half,mul1]
  have norm : (d + -i)*(d + -i)† = d*d† + 𝟙 := by
    rw [cjA,cjN,sk,neg_neg,hd]
    calc
      _ = d*d + -(i*i) := by fring
      _ = _ := by rw [sq,neg_neg]
  have nz : d + -i ≠ 𝟘 := by
    intro z
    have eq : d*d† + 𝟙*𝟙† = 𝟘 := by rw [cj1,mul1,← norm,z,zero_mul]
    exact nd (Fld.aniso d 𝟙 eq).1
  let a := r * Fld.inv (d + -i)
  have prod : a*(d + -i) = r := by
    unfold a
    rw [mulA,mulC (Fld.inv _),mulI nz,mul1]
  have na : a ≠ 𝟘 := fun z => nr (prod.symm.trans (by rw [z,zero_mul]))
  refine ⟨a,a*d,na,mul_ne na nd,?_,?_⟩
  · calc
      _ = a*a†*(d*d† + 𝟙) := by fring
      _ = (a*(d + -i))*(a*(d + -i))† := by rw [← norm]; fring
      _ = _ := by rw [prod]
  have trace : r*a† + a*r† = r*r†*(a*a†) := by
    calc
      _ = (a*(d + -i))*a† + a*(a*(d + -i))† := by rw [prod]
      _ = (d+d)*(a*a†) := by rw [cjM a (d + -i),cjA,cjN,sk,neg_neg,hd]; fring
      _ = _ := by rw [dd,hr]
  calc
    _ = 𝟙 + (r*r†*(a*a†) + -(r*a† + a*r†)) := by fring
    _ = _ := by rw [trace,addN,add0]

/-- For either sign, two nondegenerate pairs with the same diagonal
    and the same norm of the signed form can differ in orthogonality. -/
theorem tg_example (i : B₀) (sk : i† = -i) (sq : i*i = -𝟙) (s : Bool) :
    ∃ x y z : Pt B₀, h x y = 𝟘 ∧ h x z ≠ 𝟘 ∧ h y y = h x x ∧ h z z = h x x ∧
      (∀ b : Bool, ∃ v : B₀, v ≠ 𝟘 ∧ tg_form b x x = v*v†) ∧
      tg_form s x z * (tg_form s x z)† = 𝟙 ∧ det x y ≠ 𝟘 ∧ det x z ≠ 𝟘 := by
  obtain ⟨r,nr,hr,half⟩ := tg_ex_half (B₀:=B₀)
  obtain ⟨a,b,na,nb,norm,unit⟩ := tg_ex_point i sk sq r nr hr half
  obtain ⟨u,nu,normu,signed⟩ : ∃ u : B₀, u ≠ 𝟘 ∧ u*u† = a*a† ∧
      tg_form s (r,𝟘) (u,b) = 𝟙 + -(r*a†) := by
    cases s with
    | true =>
      refine ⟨-a,fun z => na (neg_inj (z.trans neg_zero.symm)),by fring,?_⟩
      dsimp only [tg_form,h]
      fring
    | false =>
      refine ⟨a,na,rfl,?_⟩
      dsimp only [tg_form,h]
      fring
  refine ⟨(r,𝟘),(𝟘,r),(u,b),?_,?_,?_,?_,tg_ex_inside r nr half,?_,?_,?_⟩
  · fring [h]
  · exact fun e => mul_ne nr (cj_ne nu) (Eq.trans (by fring [h]) e)
  · fring [h]
  · change u*u† + b*b† = r*r† + 𝟘*𝟘†
    rw [normu,norm,zero_mul,add0]
  · rw [signed]
    exact unit
  · exact fun e => mul_ne nr nr (Eq.trans (by fring [det]) e)
  exact fun e => mul_ne nr nb (Eq.trans (by fring [det]) e)

#print axioms tg_ex_half
#print axioms tg_ex_norm
#print axioms tg_ex_inside
#print axioms tg_ex_point
#print axioms tg_example
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
