import CycleModel

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 9000000
set_option maxRecDepth 24000
namespace Concise.ClaudeModel.SixPhase
open Fld RingFast
variable {F : Type} [Fld F]

/-- For four nodes the monic product supplies a quartic vanishing on
    their support. This construction also works for repeated nodes. -/
theorem quartic_nodes (a b c d : F) :
    ∃ A B C D : F, ∀ z, z=a ∨ z=b ∨ z=c ∨ z=d →
      (z*z)*(z*z) + A*cu z + B*(z*z) + C*z + D = 𝟘 := by
  refine ⟨-(a+b+c+d),a*b+a*c+a*d+b*c+b*d+c*d,-(a*b*c+a*b*d+a*c*d+b*c*d),a*b*c*d,?_⟩
  intro z hz
  refine Eq.trans (b:=(z + -a)*(z + -b)*(z + -c)*(z + -d)) ?_ ?_
  · xring [cu]
  rcases hz with rfl|rfl|rfl|rfl <;> xring

/-- Norm one makes conjugation a downward shift in the angular powers.
    After each shift the constant coefficient is the only term with
    nonzero weighted average. -/
theorem shift_quartic {A B C D z : F} (unit : z*z† = 𝟙)
    (h : (z*z)*(z*z) + A*cu z + B*(z*z) + C*z + D = 𝟘) :
    cu z + A*(z*z) + B*z + C + D*z† = 𝟘 := by
  have step : (cu z + A*(z*z) + B*z + C)*(z*z†) + D*z† = 𝟘 := by
    refine Eq.trans (b:=((z*z)*(z*z) + A*cu z + B*(z*z) + C*z + D)*z†) ?_ ?_
    · xring [cu]
    rw [h,zero_mul]
  rw [unit,mul1] at step
  exact step

theorem shift_cubic {A B D z : F} (unit : z*z† = 𝟙)
    (h : cu z + A*(z*z) + B*z + D*z† = 𝟘) :
    z*z + A*z + B + D*(z†*z†) = 𝟘 := by
  have step : (z*z + A*z + B)*(z*z†) + D*(z†*z†) = 𝟘 := by
    refine Eq.trans (b:=(cu z + A*(z*z) + B*z + D*z†)*z†) ?_ ?_
    · xring [cu]
    rw [h,zero_mul]
  rw [unit,mul1] at step
  exact step

theorem shift_square {A D z : F} (unit : z*z† = 𝟙)
    (h : z*z + A*z + D*(z†*z†) = 𝟘) :
    z + A + D*cu z† = 𝟘 := by
  have step : (z + A)*(z*z†) + D*cu z† = 𝟘 := by
    refine Eq.trans (b:=(z*z + A*z + D*(z†*z†))*z†) ?_ ?_
    · xring [cu]
    rw [h,zero_mul]
  rw [unit,mul1] at step
  exact step

theorem conjugate_moment {p q r s : F}
    (pa : p† = p) (qb : q† = q) (rc : r† = r) (sd : s† = s)
    {x y z w : F} (van : p*x+q*y+r*z+s*w = 𝟘) :
    p*x†+q*y†+r*z†+s*w† = 𝟘 := by
  have h := congrArg Fld.conj van
  rw [cjA,cjA,cjA,cjM,cjM,cjM,cjM,pa,qb,rc,sd,cj0] at h
  exact h

/-- Three angular moment equations force all four nodes to have
    the same fourth power, even without positivity of the weights. -/
theorem common_fourth (a b c d p q r s : F)
    (ua : a*a† = 𝟙) (ub : b*b† = 𝟙) (uc : c*c† = 𝟙) (ud : d*d† = 𝟙)
    (pa : p† = p) (qb : q† = q) (rc : r† = r) (sd : s† = s)
    (mass : p+q+r+s = four) (m1 : p*a+q*b+r*c+s*d = 𝟘)
    (m2 : p*(a*a)+q*(b*b)+r*(c*c)+s*(d*d) = 𝟘)
    (m3 : p*cu a+q*cu b+r*cu c+s*cu d = 𝟘) :
    ∀ z, z=a ∨ z=b ∨ z=c ∨ z=d → (z*z)*(z*z) = (a*a)*(a*a) := by
  obtain ⟨A,B,C,D,van⟩ := quartic_nodes a b c d
  have n1 := conjugate_moment pa qb rc sd m1
  have n2 := conjugate_moment pa qb rc sd m2
  have n3 := conjugate_moment pa qb rc sd m3
  have hn : p+q+r+s ≠ 𝟘 := fun h => (mul_ne two_ne two_ne) (mass.symm.trans h)
  have unit (z : F) (hz : z=a ∨ z=b ∨ z=c ∨ z=d) : z*z† = 𝟙 := by
    rcases hz with rfl|rfl|rfl|rfl
    · exact ua
    · exact ub
    · exact uc
    · exact ud
  have weight (f : F → F) (zero : ∀ z, z=a ∨ z=b ∨ z=c ∨ z=d → f z = 𝟘) :
      p*f a + q*f b + r*f c + s*f d = 𝟘 := by
    rw [zero a (.inl rfl),zero b (.inr (.inl rfl)),zero c (.inr (.inr (.inl rfl))),
      zero d (.inr (.inr (.inr rfl)))]
    xring
  have one (z : F) (hz : z=a ∨ z=b ∨ z=c ∨ z=d) :=
    shift_quartic (unit z hz) (van z hz)
  have zC : C = 𝟘 := by
    have v := weight (fun z => cu z + A*(z*z) + B*z + C + D*z†) one
    apply mul_cancel hn
    refine Eq.trans (b:=(p*cu a+q*cu b+r*cu c+s*cu d) +
      A*(p*(a*a)+q*(b*b)+r*(c*c)+s*(d*d)) + B*(p*a+q*b+r*c+s*d) +
      (p+q+r+s)*C + D*(p*a†+q*b†+r*c†+s*d†)) ?_ ?_
    · rw [m3,m2,m1,n1]
      xring
    refine Eq.trans (Eq.trans ?_ v) (mul_zero _).symm
    xring [cu]
  have second (z : F) (hz : z=a ∨ z=b ∨ z=c ∨ z=d) :
      z*z + A*z + B + D*(z†*z†) = 𝟘 := by
    have h := one z hz
    rw [zC,add0] at h
    exact shift_cubic (unit z hz) h
  have zB : B = 𝟘 := by
    have v := weight (fun z => z*z + A*z + B + D*(z†*z†)) second
    apply mul_cancel hn
    refine Eq.trans (b:=(p*(a*a)+q*(b*b)+r*(c*c)+s*(d*d)) + A*(p*a+q*b+r*c+s*d) +
      (p+q+r+s)*B + D*(p*(a*a)†+q*(b*b)†+r*(c*c)†+s*(d*d)†)) ?_ ?_
    · rw [m2,m1,n2]
      xring
    refine Eq.trans (Eq.trans ?_ v) (mul_zero _).symm
    xring
  have third (z : F) (hz : z=a ∨ z=b ∨ z=c ∨ z=d) :
      z + A + D*cu z† = 𝟘 := by
    have h := second z hz
    rw [zB,add0] at h
    exact shift_square (unit z hz) h
  have zA : A = 𝟘 := by
    have v := weight (fun z => z + A + D*cu z†) third
    apply mul_cancel hn
    refine Eq.trans (b:=(p*a+q*b+r*c+s*d) + (p+q+r+s)*A +
      D*(p*(cu a)†+q*(cu b)†+r*(cu c)†+s*(cu d)†)) ?_ ?_
    · rw [m1,n3]
      xring
    refine Eq.trans (Eq.trans ?_ v) (mul_zero _).symm
    xring [cu]
  have common (z : F) (hz : z=a ∨ z=b ∨ z=c ∨ z=d) : (z*z)*(z*z) = -D := by
    have h := van z hz
    rw [zA,zB,zC,zero_mul,zero_mul,zero_mul,add0,add0,add0] at h
    exact neg_unique ((addC _ _).trans h)
  exact fun z hz => (common z hz).trans (common a (.inl rfl)).symm

theorem fourth_alternative {a z : F} (ua : a*a† = 𝟙)
    (eq : (z*z)*(z*z) = (a*a)*(a*a)) :
    z*z = a*a ∨ ∃ i : F, i*i = -𝟙 := by
  rcases Fld.dec (z*z) (a*a) with h|h
  · exact .inl h
  have diff : z*z + -(a*a) ≠ 𝟘 :=
    fun h0 => h (neg_inj (neg_unique h0).symm)
  have opp : a*a + z*z = 𝟘 := by
    apply mul_cancel diff
    refine Eq.trans (b:=(z*z)*(z*z) + -((a*a)*(a*a))) ?_ ?_
    · xring
    rw [eq,addN,mul_zero]
  right
  refine ⟨z*a†,?_⟩
  calc
    _ = (z*z)*(a†*a†) := by xring
    _ = -(a*a† * (a*a†)) := by rw [neg_unique opp]; xring
    _ = -𝟙 := by rw [ua,mul1]

/-- The second moment rules out a single common square. The remaining
    alternative gives an actual square root of minus one. -/
theorem four_root (a b c d p q r s : F)
    (ua : a*a† = 𝟙) (ub : b*b† = 𝟙) (uc : c*c† = 𝟙) (ud : d*d† = 𝟙)
    (pa : p† = p) (qb : q† = q) (rc : r† = r) (sd : s† = s)
    (mass : p+q+r+s = four) (m1 : p*a+q*b+r*c+s*d = 𝟘)
    (m2 : p*(a*a)+q*(b*b)+r*(c*c)+s*(d*d) = 𝟘)
    (m3 : p*cu a+q*cu b+r*cu c+s*cu d = 𝟘) :
    ∃ i : F, i*i = -𝟙 := by
  have all := common_fourth a b c d p q r s ua ub uc ud pa qb rc sd mass m1 m2 m3
  rcases fourth_alternative ua (all b (.inr (.inl rfl))) with hb|yes
  · rcases fourth_alternative ua (all c (.inr (.inr (.inl rfl)))) with hc|yes
    · rcases fourth_alternative ua (all d (.inr (.inr (.inr rfl)))) with hd|yes
      · rw [hb,hc,hd] at m2
        have bad : (p+q+r+s)*(a*a) = 𝟘 := Eq.trans (by xring) m2
        rw [mass] at bad
        have na : a ≠ 𝟘 := by
          intro h
          rw [h,zero_mul] at ua
          exact Fld.one_ne_zero ua.symm
        exact (mul_ne (mul_ne two_ne two_ne) (mul_ne na na) bad).elim
      exact yes
    exact yes
  exact yes

#print axioms quartic_nodes
#print axioms shift_quartic
#print axioms shift_cubic
#print axioms shift_square
#print axioms conjugate_moment
#print axioms common_fourth
#print axioms fourth_alternative
#print axioms four_root
end Concise.ClaudeModel.SixPhase
