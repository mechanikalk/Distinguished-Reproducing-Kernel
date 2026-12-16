import AngularReadQuartic

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.AngularRead
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F] {S : F → Prop} {L : (F → F) → F} {a b c d x y z : F}

/-- Even an unnormalised cubic supported at one direction suffices. -/
theorem isolated (p : Sampled S L) (h : Angular L) (u : ∀ z, S z → z*z† = 𝟙)
    (sx : S x) (atx : a + b*x + c*(x*x) + d*cu x ≠ 𝟘)
    (off : ∀ z, S z → z ≠ x → a + b*z + c*(z*z) + d*cu z = 𝟘) :
    ∀ z, S z → (z*z)*(z*z) = (x*x)*(x*x) := by
  have q (z : F) (hz : S z) :
      d*((z*z)*(z*z)) + (c + -(x*d))*cu z + (b + -(x*c))*(z*z) +
        (a + -(x*b))*z + -(x*a) = 𝟘 := by
    refine Eq.trans (b:=(z + -x)*(a + b*z + c*(z*z) + d*cu z)) ?_ ?_
    · xring [cu]
    rcases Fld.dec z x with e|ne
    · rw [e,addN,zero_mul]
    rw [off z hz ne,mul_zero]
  obtain ⟨ea,eb,ec⟩ := middle p h u q
  have nd : d ≠ 𝟘 := by
    intro eq
    rw [eq,mul_zero,neg_zero,add0] at ec
    rw [ec,mul_zero,neg_zero,add0] at eb
    rw [eb,mul_zero,neg_zero,add0] at ea
    apply atx
    rw [ea,eb,ec,eq]
    xring
  have common (z : F) (hz : S z) : d*((z*z)*(z*z)) = -(-(x*a)) := by
    have e := q z hz
    rw [ea,eb,ec,zero_mul,zero_mul,zero_mul,add0,add0,add0] at e
    exact neg_unique ((addC _ _).trans e)
  exact fun z hz => mul_cancel nd ((common z hz).trans (common x sx).symm)

/-- The single product of a linear reading with a cubic reading gives
    the same constraint. -/
theorem product (p : Sampled S L) (h : Angular L) (u : ∀ z, S z → z*z† = 𝟙)
    (rep : ∀ z, S z → z*cu z = a + b*z + c*(z*z) + d*cu z) :
    ∀ x, S x → ∀ z, S z → (z*z)*(z*z) = (x*x)*(x*x) := by
  have q (z : F) (hz : S z) :
      (-𝟙)*((z*z)*(z*z)) + d*cu z + c*(z*z) + b*z + a = 𝟘 := by
    refine Eq.trans (b:=(a + b*z + c*(z*z) + d*cu z) + -(z*cu z)) ?_ ?_
    · xring [cu]
    rw [rep z hz,addN]
  obtain ⟨eb,ec,ed⟩ := middle p h u q
  have common (z : F) (hz : S z) : (z*z)*(z*z) = a := by
    refine Eq.trans (b:=z*cu z) ?_ ?_
    · xring [cu]
    rw [rep z hz,eb,ec,ed]
    xring
  exact fun x sx z sz => (common z sz).trans (common x sx).symm

theorem inhabited (p : Sampled S L) (h : Angular L) : ∃ x, S x := by
  have con := (moments p h).1
  have ne : L (fun _ => 𝟙) ≠ L (fun _ => 𝟘) := by
    rw [con,con,one_mul,zero_mul]
    exact mul_ne two_ne two_ne
  obtain ⟨x,hx,_⟩ := separate p _ _ ne
  exact ⟨x,hx⟩

/-- Extract the phase as the relative direction between two samples. -/
theorem relative (p : Sampled S L) (h : Angular L) (u : ∀ z, S z → z*z† = 𝟙)
    (sx : S x) (common : ∀ z, S z → (z*z)*(z*z) = (x*x)*(x*x)) :
    ∃ y, S y ∧ (y*x†)*(y*x†) = -𝟙 ∧ (y*x†)† = -(y*x†) := by
  obtain ⟨con,_,m,_⟩ := moments p h
  have ux := u x sx
  have nx : x ≠ 𝟘 := fun eq => one_ne_zero (by rw [←ux,eq,zero_mul])
  have ne : L (fun _ => x*x) ≠ L (fun z => z*z) := by
    rw [con,m]
    exact mul_ne (mul_ne nx nx) (mul_ne two_ne two_ne)
  obtain ⟨y,sy,diff⟩ := separate p _ _ ne
  have diff' : x*x + -(y*y) ≠ 𝟘 :=
    fun h0 => diff (neg_inj (neg_unique h0).symm)
  have opp : x*x + y*y = 𝟘 := by
    apply mul_cancel diff'
    refine Eq.trans (b:=(x*x)*(x*x) + -((y*y)*(y*y))) ?_ ?_
    · xring
    rw [common y sy,addN,mul_zero]
  have sq : (y*x†)*(y*x†) = -𝟙 := by
    calc
      _ = (y*y)*(x†*x†) := by xring
      _ = -(x*x† * (x*x†)) := by rw [neg_unique opp]; xring
      _ = -𝟙 := by rw [ux,mul1]
  exact ⟨y,sy,sq,CycleForms.forced_skew sq⟩

#print axioms isolated
#print axioms product
#print axioms inhabited
#print axioms relative
end Concise.FieldModel.AngularRead
