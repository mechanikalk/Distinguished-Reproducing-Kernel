import GrowthRay
import GrowthBoost
import GrowthCompact

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.PhaseGrowth
open ClaudeModel ClaudeModel.Fld ClaudeModel.CycleForms
variable {F X : Type} [Fld F]

/-- A self-adjoint motion of the signed form can reach each spatial
    vector from the time axis. No formula or linearity is assumed. -/
def Boosts (F : Type) [Fld F] :=
  ∀ v : Pt F, ∃ B : P3 F → P3 F,
    (B (𝟙,po)).2 = v ∧ (∀ x y, hh (B x) y = hh x (B y)) ∧
    ∀ x y, hhMinus (B x) (B y) = hhMinus x y

theorem first_time {v : Pt F} {B : P3 F → P3 F} (image : (B (𝟙,po)).2=v)
    (self : ∀ x y, hh (B x) y = hh x (B y))
    (keep : ∀ x y, hhMinus (B x) (B y) = hhMinus x y) :
    ∃ a : F, a†=a ∧ a*a=𝟙+h v v := by
  let e : P3 F := (𝟙,po)
  have r (w : P3 F) : hh e w = w.1† := by unfold e; fring [hh,po]
  have l (w : P3 F) : hh w e = w.1 := by unfold e; fring [hh,po]
  have fix : (B e).1†=(B e).1 := (r _).symm.trans ((self e e).symm.trans (l _))
  refine ⟨_,fix,?_⟩
  have line (w : P3 F) : w.1*w.1† = hhMinus w w + h w.2 w.2 := by
    fring [hhMinus,h]
  have top : hhMinus e e = 𝟙 := by unfold e; fring [hhMinus,po]
  change (B e).2=v at image
  exact (congrArg (fun c => (B e).1*c) fix.symm).trans
    ((line _).trans (by rw [keep,top,image]))

theorem nonpole {a : F} (fa : a†=a) :
    ∃ t : F, t†=t ∧ t*t=a*a ∧ 𝟙+t≠𝟘 := by
  rcases Fld.dec (𝟙+a) 𝟘 with p|n
  · have eq := neg_unique p
    refine ⟨𝟙,cj1,?_,two_ne⟩
    rw [eq,neg_mul,mul_neg,neg_neg]
  exact ⟨a,fa,rfl,n⟩

/-- The height of the boost and the scale of the compact rotation
    are reciprocal. Both operators preserve their own homogeneous forms. -/
theorem coefficients (st : StableReturn (compactPoint (F:=F)) negPoint) (v : Pt F) :
    ∃ a b c d : F, a†=a ∧ b†=b ∧ c†=c ∧ d†=d ∧
      a*a=𝟙+h v v ∧ (𝟙+a)*b=𝟙 ∧ a*c=𝟙 ∧ (𝟙+c)*d=𝟙 ∧
      c*c + h (sm c v) (sm c v) = 𝟙 := by
  obtain ⟨z,hz⟩ := norm_witness v
  obtain ⟨u,hu⟩ : ∃ u : F, u*u† = 𝟙*𝟙† + z*z† := Fld.pyth _ _
  obtain ⟨t,ft,p⟩ := (stable_iff F).mp st u
  obtain ⟨a,fa,eq,n⟩ := nonpole ft
  rw [p,hu,cj1,mul1,hz] at eq
  have na : a ≠ 𝟘 := fun e => read_diag_positive v (eq.symm.trans (by rw [e,mul_zero]))
  let b := Fld.inv (𝟙+a)
  let c := Fld.inv a
  have inv : (𝟙+a)*b=𝟙 := mulI n
  have ac : a*c=𝟙 := mulI na
  have fc := self_conj_inv fa ac
  have fb := self_conj_inv (by rw [cjA,cj1,fa]) inv
  have ic : (𝟙+c)*(a*b)=𝟙 := by
    calc
      _ = (a + a*c)*b := by fring
      _ = 𝟙 := by rw [ac,addC,inv]
  refine ⟨a,b,c,a*b,fa,fb,fc,by rw [cjM,fa,fb],eq,inv,ac,ic,?_⟩
  rw [h_sm_left,h_sm_right,fc]
  calc
    _ = (𝟙+h v v)*(c*c) := by fring
    _ = (a*c)*(a*c) := by rw [← eq]; fring
    _ = 𝟙 := by rw [ac,mul1]

theorem boosts_iff (F : Type) [Fld F] :
    Boosts F ↔ StableReturn (compactPoint (F:=F)) negPoint := by
  constructor
  · intro avail
    apply (stable_iff F).mpr
    apply (fixed_norm_iff_one F).mpr
    intro z
    obtain ⟨_,image,self,keep⟩ := avail (z,𝟘)
    obtain ⟨a,fa,q⟩ := first_time image self keep
    have hx : h (z,(𝟘 : F)) (z,𝟘) = z*z† := by fring [h]
    rw [hx] at q
    have n : a ≠ 𝟘 := by
      intro eq
      apply read_diag_positive (z,(𝟘 : F))
      rw [hx,← q,eq,mul_zero]
    have inv := mulI n
    refine ⟨_,self_conj_inv fa inv,?_⟩
    rw [← q]
    exact Eq.trans (by fring : Fld.inv a * Fld.inv a * (a*a) = (a*Fld.inv a)*(a*Fld.inv a))
      (by rw [inv,mul1])
  intro st v
  obtain ⟨a,b,_,_,fa,fb,_,_,sq,inv,_⟩ := coefficients st v
  exact ⟨fullBoost a b v,congrArg Prod.snd (full_first a b v),
    full_self fa fb v,full_negative fa fb sq inv⟩

/-- The same v supplies the two finite motions, a matched diagonal
    label and a common fixed representative under every input symmetry. -/
theorem paired (st : StableReturn (compactPoint (F:=F)) negPoint) (v : Pt F) :
    ∃ (a c : F) (y : Pt F) (B U : P3 F → P3 F),
      a*c=𝟙 ∧ y=sm c v ∧ B (𝟙,po)=(a,v) ∧ U (𝟙,po)=(c,y) ∧
      StableAt compactPoint negPoint v y ∧ negPoint y y=compactPoint v v ∧
      (∀ x z, hh (B x) z = hh x (B z)) ∧
      (∀ x z, hh (U x) z + -(hh x (U z)) = two * hh (compact y x) z) ∧
      (∀ x z, hhMinus (B x) (B z) = hhMinus x z) ∧
      ∀ x z, hh (U x) (U z) = hh x z := by
  obtain ⟨a,b,c,d,fa,fb,fc,fd,sq,inv,ac,ic,sc⟩ := coefficients st v
  refine ⟨a,c,sm c v,fullBoost a b v,fullCompact c d (sm c v),
    ac,rfl,full_first _ _ _,compact_first _ _ _,fixed_scale fc v,?_,
    full_self fa fb v,compact_skew_part fc fd _,full_negative fa fb sq inv,
    compact_orthogonal fc fd sc ic⟩
  apply (scale_diagonal v fc).mpr
  have q : c*c*(𝟙+h v v)=𝟙 := by
    rw [← sq]
    exact Eq.trans (by fring : c*c*(a*a) = (a*c)*(a*c)) (by rw [ac,mul1])
  rw [q]

#print axioms Boosts
#print axioms first_time
#print axioms nonpole
#print axioms coefficients
#print axioms boosts_iff
#print axioms paired
end Concise.FieldModel.PhaseGrowth
