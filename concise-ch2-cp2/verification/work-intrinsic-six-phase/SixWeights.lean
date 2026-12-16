import CycleModel

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
namespace Concise.ClaudeModel.SixPhase
open Fld RingFast
variable {F : Type} [Fld F] {t j b : F}

/-- Write z = (b-1) + b j with b(1+t)=2. Keeping b factored avoids
    expanding the trace into larger integer coefficients. -/
theorem phase_weight (real : b† = b) (gain : b * (𝟙+t) = two)
    (sk : j† = -j) (jj : j*j = -t) :
    ∃ z : F, z*z† = 𝟙 ∧ z*z + z†*z† = two + -(four * (b*b*t)) := by
  let z := b + -𝟙 + b*j
  have bar : z† = b + -𝟙 + -(b*j) := by
    unfold z
    rw [cjA,cjA,cjN,cj1,cjM,real,sk,mul_neg]
  have norm : z*z† = 𝟙 := by
    calc
      z*z† = (b + -𝟙)*(b + -𝟙) + -(b*b*(j*j)) := by rw [bar]; unfold z; xring
      _ = 𝟙 + b*(b*(𝟙+t) + -two) := by rw [jj]; xring [two]
      _ = 𝟙 := by rw [gain,addN,mul_zero,add0]
  refine ⟨z,norm,?_⟩
  calc
    z*z + z†*z† = two*(z*z†) + four * (b*b*(j*j)) := by
      rw [bar]
      unfold z
      xring [four,two]
    _ = two + -(four * (b*b*t)) := by rw [norm,mul1,jj,mul_neg,mul_neg]

/-- The numerator for the first weight is 3 ((1-t)²+5). Each factor
    is a sum of norms, hence the numerator itself is a norm. -/
theorem norm_numerator (fix : t† = t) :
    ∃ u : F, u*u† = three * ((𝟙 + -t)*(𝟙 + -t) + (four + 𝟙)) := by
  have sums (u v : F) : ∃ p, p*p† = u*u† + v*v† := Fld.pyth u v
  obtain ⟨d,hd⟩ := sums (𝟙:F) 𝟙
  obtain ⟨p,hp⟩ := sums d 𝟙
  obtain ⟨q,hq⟩ := sums (two:F) 𝟙
  obtain ⟨r,hr⟩ := sums (𝟙 + -t) q
  have a : p*p† = three := by rw [hp,hd]; xring [three]
  have c : r*r† = (𝟙 + -t)*(𝟙 + -t) + (four + 𝟙) := by
    rw [hr,hq,cjA,cjN,fix]
    xring [four,two]
  exact ⟨p*r,(by xring : (p*r)*(p*r)† = p*p†*(r*r†)).trans (by rw [a,c])⟩

theorem numerator_sum (sq : t*t = two) :
    three * ((𝟙 + -t)*(𝟙 + -t) + (four + 𝟙)) + two * (t * ((𝟙+t)*(𝟙+t))) =
      two * (four*four) := by
  calc
    _ = two * (four*four) + (two*t + (four+three))*(t*t + -two) := by
      xring [four,three,two]
    _ = _ := by rw [sq,addN,mul_zero,add0]

/-- A factor j(1+t)/4 gives the two equal phase weights. -/
theorem weights {t j : F} (sq : t*t = two) (fix : t† = t)
    (sk : j† = -j) (jj : j*j = -t) :
    ∃ z r s : F, z*z† = 𝟙 ∧ r*r† + (s*s† + s*s†) = two ∧
      r*r† + s*s†*(z*z + z†*z†) = 𝟘 := by
  let b : F := two * (t + -𝟙)
  have real : b† = b := by
    unfold b
    rw [cjM,cjA,cjN,cj1,fix]
    xring [two]
  have gain : b * (𝟙+t) = two := by
    calc
      _ = two * (t*t + -𝟙) := by unfold b; xring
      _ = two := by rw [sq]; xring [two]
  obtain ⟨z,unit,trace⟩ := phase_weight real gain sk jj
  obtain ⟨u,hu⟩ := norm_numerator fix
  let k : F := Fld.inv four
  have div : four * k = 𝟙 := mulI (mul_ne two_ne two_ne)
  have ck := self_conj_inv (by xring [four,two]) div
  let r := u*k
  let s := j*(𝟙+t)*k
  have prod (p q : F) : (p*q)*(p*q)† = (p*p†)*(q*q†) := by xring
  have ss : s*s† = t*((𝟙+t)*(𝟙+t))*(k*k) := by
    unfold s
    rw [prod,prod,sk,mul_neg,jj,neg_neg,cjA,cj1,fix,ck]
  have total : r*r† + (s*s† + s*s†) = two := by
    calc
      _ = (u*u† + two * (t*((𝟙+t)*(𝟙+t))))*(k*k) := by
        unfold r
        rw [ss,prod,ck]
        xring [two]
      _ = two * (four*four)*(k*k) := by rw [hu,numerator_sum sq]
      _ = two * (four*k)*(four*k) := by xring
      _ = two := by rw [div,mul1,mul1]
  have hit : s*s† * (four*(b*b*t)) = two := by
    calc
      _ = t*t * ((two*(b*(𝟙+t)))*k) * ((two*(b*(𝟙+t)))*k) := by
        rw [ss]
        xring [four]
      _ = two * (four*k)*(four*k) := by rw [sq,gain]; rfl
      _ = two := by rw [div,mul1,mul1]
  refine ⟨z,r,s,unit,total,?_⟩
  calc
    _ = r*r† + (s*s† + s*s†) + -(s*s† * (four*(b*b*t))) := by
      rw [trace]
      xring [two]
    _ = 𝟘 := by rw [total,hit,addN]

#print axioms phase_weight
#print axioms norm_numerator
#print axioms numerator_sum
#print axioms weights
end Concise.ClaudeModel.SixPhase
