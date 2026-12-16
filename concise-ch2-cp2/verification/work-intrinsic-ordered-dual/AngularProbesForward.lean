import AngularProbes

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 14000000
set_option maxRecDepth 24000
namespace Concise.FieldModel.AngularRead
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F] {S : F → Prop} {L : (F → F) → F} {x : F}

/-- Each ordinary column gives a cubic in the input on the first axis.
    The column's own point may have two nonzero coordinates. -/
theorem forward_column (v : Pt F) :
    ∃ a b c d, ∀ z : F, (compactPoint (z,𝟘) v).1 = a+b*z+c*(z*z)+d*cu z := by
  refine ⟨𝟙,three*v.1†,three*(v.1†*v.1†),cu v.1†,?_⟩
  intro z
  change cu (𝟙+(z*v.1†+𝟘*v.2†)) = _
  rw [zero_mul,add0]
  xring [cu,three]

theorem forward_sum (r s t u : Pt F) (a b c d : F) :
    ∃ A B C D, ∀ z : F,
      a*(compactPoint (z,𝟘) r).1+b*(compactPoint (z,𝟘) s).1+
      c*(compactPoint (z,𝟘) t).1+d*(compactPoint (z,𝟘) u).1 =
        A+B*z+C*(z*z)+D*cu z := by
  obtain ⟨r₀,r₁,r₂,r₃,m⟩ := forward_column r
  obtain ⟨s₀,s₁,s₂,s₃,n⟩ := forward_column s
  obtain ⟨t₀,t₁,t₂,t₃,p⟩ := forward_column t
  obtain ⟨u₀,u₁,u₂,u₃,q⟩ := forward_column u
  refine ⟨a*r₀+b*s₀+c*t₀+d*u₀,a*r₁+b*s₁+c*t₁+d*u₁,
          a*r₂+b*s₂+c*t₂+d*u₂,a*r₃+b*s₃+c*t₃+d*u₃,?_⟩
  intro z
  rw [m,n,p,q]
  xring

/-- The factors 18, 6 and 3 are ordinary field sums of the unit.
    Three finite differences recover the first three powers, including
    the linear component of the original coordinate. -/
theorem forward_differences (z : F) :
    let k := fun v => (compactPoint (z,𝟘) (v,𝟘)).1
    let n : F := three*six
    n*z = six*k 𝟙 + -(two*k (-𝟙)) + -k two + -(three*k 𝟘) ∧
    n*(z*z) = three*k 𝟙 + three*k (-𝟙) + -(six*k 𝟘) ∧
    n*cu z = three*k two + -(nine*k 𝟙) + -(three*k (-𝟙)) + nine*k 𝟘 := by
  intro k n
  have read (v : F) : k v = cu (𝟙+v†*z) := by
    change cu (𝟙+(z*v†+𝟘*𝟘†)) = _
    rw [zero_mul,add0,mulC z]
  have fixed : (two:F)† = two := by unfold two; rw [cjA,cj1]
  rw [read,read,read,read,cj0,cj1,cjN,cj1,fixed]
  unfold n
  exact ⟨by xring [cu,six,three,two],by xring [cu,six,three,two],
    by xring [cu,six,nine,three,two]⟩

/-- Four ordinary columns span all cubic readings. -/
theorem forward_span (a b c d : F) :
    ∃ A B C D, ∀ z : F, a+b*z+c*(z*z)+d*cu z =
      A*(compactPoint (z,𝟘) (𝟘,𝟘)).1+B*(compactPoint (z,𝟘) (𝟙,𝟘)).1+
      C*(compactPoint (z,𝟘) (-𝟙,𝟘)).1+D*(compactPoint (z,𝟘) (two,𝟘)).1 := by
  let n : F := three*six
  have live : n ≠ 𝟘 := mul_ne three_ne six_ne
  let v := Fld.inv n
  refine ⟨v*(n*a+ -(three*b) + -(six*c) + nine*d),v*(six*b+three*c+ -(nine*d)),
          v*(-(two*b)+three*c+ -(three*d)),v*(-b+three*d),?_⟩
  intro z
  have key : (compactPoint (z,𝟘) (𝟘,𝟘)).1 = 𝟙 := by
    change cu (𝟙+(z*𝟘†+𝟘*𝟘†)) = _
    rw [cj0,mul_zero,mul_zero,add0,add0]
    unfold cu
    rw [mul1,mul1]
  obtain ⟨q,r,s⟩ := forward_differences z
  calc
    _ = v*(n*(a+b*z+c*(z*z)+d*cu z)) := by
      unfold v
      rw [←mulA (Fld.inv n) n,mulC (Fld.inv n),mulI live,one_mul]
    _ = v*(n*a*(compactPoint (z,𝟘) (𝟘,𝟘)).1 + b*(n*z) + c*(n*(z*z)) + d*(n*cu z)) := by
      rw [key]
      xring
    _ = _ := by
      change n*z = _ at q
      change n*(z*z) = _ at r
      change n*cu z = _ at s
      rw [q,r,s]
      xring

/-- A reversed row is writable exactly when four forward columns suffice.
    The columns used for every row can be fixed in advance. -/
theorem columns_iff (v : F) :
    (∃ a b c d, ∀ z, S z → compactPoint (v,𝟘) (z,𝟘) = (a+b*z+c*(z*z)+d*cu z,𝟘)) ↔
    (∃ A B C D, ∀ z, S z → compactPoint (v,𝟘) (z,𝟘) =
      (A*(compactPoint (z,𝟘) (𝟘,𝟘)).1+B*(compactPoint (z,𝟘) (𝟙,𝟘)).1+
       C*(compactPoint (z,𝟘) (-𝟙,𝟘)).1+D*(compactPoint (z,𝟘) (two,𝟘)).1,𝟘)) := by
  constructor
  · rintro ⟨a,b,c,d,read⟩
    obtain ⟨A,B,C,D,eq⟩ := forward_span a b c d
    refine ⟨A,B,C,D,fun z sz => ?_⟩
    rw [read z sz,eq z]
  rintro ⟨A,B,C,D,read⟩
  obtain ⟨a,b,c,d,eq⟩ := forward_sum (𝟘,𝟘) (𝟙,𝟘) (-𝟙,𝟘) (two,𝟘) A B C D
  refine ⟨a,b,c,d,fun z sz => ?_⟩
  rw [read z sz,eq z]

/-- The test uses the compact table in the two input orders. All
    coefficients and column locations are independent of the sample. -/
theorem forward_iff (p : Sampled S L) (h : Angular L) (u : ∀ z, S z → z*z† = 𝟙)
    (nx : x ≠ 𝟘) :
    (∀ v, v = x ∨ v = -x → ∃ A B C D, ∀ z, S z →
      compactPoint (v,𝟘) (z,𝟘) =
      (A*(compactPoint (z,𝟘) (𝟘,𝟘)).1+B*(compactPoint (z,𝟘) (𝟙,𝟘)).1+
       C*(compactPoint (z,𝟘) (-𝟙,𝟘)).1+D*(compactPoint (z,𝟘) (two,𝟘)).1,𝟘)) ↔
      ∃ a b c d, ∀ z, S z → z† = a+b*z+c*(z*z)+d*cu z := by
  refine Iff.trans ?_ (probes_iff p h u nx)
  exact ⟨fun t v hv => (columns_iff v).mpr (t v hv),
         fun t v hv => (columns_iff v).mp (t v hv)⟩

/-- Allowing arbitrary column locations, including off the axis, gives
    the same test. The four locations serve both probe rows. -/
theorem free_columns_iff (p : Sampled S L) (h : Angular L) (u : ∀ z, S z → z*z† = 𝟙)
    (nx : x ≠ 𝟘) :
    (∃ r s t w : Pt F, ∀ v, v = x ∨ v = -x → ∃ A B C D, ∀ z, S z →
      compactPoint (v,𝟘) (z,𝟘) =
      (A*(compactPoint (z,𝟘) r).1+B*(compactPoint (z,𝟘) s).1+
       C*(compactPoint (z,𝟘) t).1+D*(compactPoint (z,𝟘) w).1,𝟘)) ↔
      ∃ a b c d, ∀ z, S z → z† = a+b*z+c*(z*z)+d*cu z := by
  constructor
  · rintro ⟨r,s,t,w,all⟩
    apply (probes_iff p h u nx).mp
    intro v hv
    obtain ⟨A,B,C,D,read⟩ := all v hv
    obtain ⟨a,b,c,d,eq⟩ := forward_sum r s t w A B C D
    refine ⟨a,b,c,d,fun z sz => ?_⟩
    rw [read z sz,eq z]
  exact fun rep => ⟨(𝟘,𝟘),(𝟙,𝟘),(-𝟙,𝟘),(two,𝟘),(forward_iff p h u nx).mpr rep⟩

#print axioms forward_column
#print axioms forward_sum
#print axioms forward_differences
#print axioms forward_span
#print axioms columns_iff
#print axioms forward_iff
#print axioms free_columns_iff
end Concise.FieldModel.AngularRead
