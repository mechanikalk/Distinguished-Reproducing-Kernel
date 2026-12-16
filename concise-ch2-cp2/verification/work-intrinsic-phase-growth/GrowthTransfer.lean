import GrowthRead
import GrowthRoots
import GrowthStabilizer

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.PhaseGrowth
open ClaudeModel ClaudeModel.Fld ClaudeModel.CycleForms
variable {F X : Type} [Fld F]

theorem swap (x y : Pt F) : (h x y)† = h y x := by fring [h]

theorem equality_of_gram {x y : Pt F}
    (yy : h y y = h x x) (yx : h y x = h x x) : y=x := by
  have xy := (swap y x).symm.trans ((congrArg Fld.conj yx).trans (read_diag_fixed x))
  let d : Pt F := (y.1 + -x.1, y.2 + -x.2)
  have eq : h d d = 𝟘 := by
    calc
      h d d = (h y y + -(h y x)) + (h x x + -(h x y)) := by unfold d; fring [h]
      _ = 𝟘 := by rw [yy,yx,xy,addN,add0]
  have z := Fld.aniso d.1 d.2 eq
  exact Prod.ext (neg_inj (neg_unique z.1).symm) (neg_inj (neg_unique z.2).symm)

/-- Two signed labels pin the mixed product on a fixed scalar ray.
    The map is not assumed linear. Even surjectivity is unused here. -/
theorem fixed_scale {a : F} (fa : a†=a) (x : Pt F) :
    StableAt compactPoint negPoint x (sm a x) := by
  intro g _ gx pair
  let y := sm a x
  have rev : h x y = h y x := by
    unfold y
    rw [h_sm_right,fa,h_sm_left]
  have fx : (h y x)† = h y x := (swap y x).trans rev
  have fy : (h x y)† = h x y := (swap x y).trans rev.symm
  have base (u : Pt F) : h (g u) (g u) = h u u := by
    have b := pair.elim (fun p => p u u) (fun p => p u u)
    exact fixed_read (read_diag_fixed u) b.1 (congrArg Prod.fst b.2)
  have test : h (g y) (g x) = h y x := by
    rcases pair with l|r
    · exact fixed_read fx (l y x).1 (congrArg Prod.fst (l y x).2)
    exact (fixed_read fy (r y x).1 (congrArg Prod.fst (r y x).2)).trans rev
  rw [gx] at test
  apply equality_of_gram (base y)
  exact (h_sm_right a (g y) x).trans ((congrArg (fun t => a†*t) test).trans
    (h_sm_right a y x).symm)

theorem norm_witness (x : Pt F) : ∃ z : F, z*z† = h x x :=
  Fld.pyth x.1 x.2

theorem scale_diagonal (x : Pt F) {a : F} (fa : a†=a) :
    negPoint (sm a x) (sm a x) = compactPoint x x ↔
      (a*a*(𝟙 + h x x))*h x x = 𝟙*h x x := by
  refine (diagonal_read x (sm a x)).trans ?_
  rw [h_sm_left,h_sm_right,fa]
  have eq : (𝟙 + h x x)*(𝟙 + -(a*(a*h x x))) =
      𝟙 + (𝟙*h x x + -((a*a*(𝟙+h x x))*h x x)) := by fring
  rw [eq]
  constructor
  · intro q
    exact neg_inj (neg_unique (add_cancel (q.trans (add0 _).symm)))
  intro q
  rw [q,addN,add0]

theorem stable_iff (F : Type) [Fld F] :
    StableReturn (compactPoint (F:=F)) negPoint ↔
      ∀ z : F, ∃ b : F, b†=b ∧ b*b=z*z† := by
  refine Iff.trans ?_ (fixed_norm_iff_one F).symm
  constructor
  · intro move z
    rcases Fld.dec z 𝟘 with eq|ne
    · refine ⟨𝟙,cj1,?_⟩
      rw [eq,zero_mul,add0,mul1,mul1]
    let x := (z,(𝟘 : F))
    obtain ⟨y,hit,st⟩ := move x
    obtain ⟨a,fa,rfl⟩ := axial_stable ne st
    have v := (scale_diagonal x fa).mp hit
    have hx : h x x = z*z† := by unfold x; fring [h]
    rw [hx,mulC _ (z*z†),mulC 𝟙] at v
    exact ⟨a,fa,mul_cancel (mul_ne ne (cj_ne ne)) v⟩
  intro fix x
  obtain ⟨z,hz⟩ := norm_witness x
  obtain ⟨a,fa,p⟩ := fix z
  rw [hz] at p
  refine ⟨sm a x,(scale_diagonal x fa).mpr ?_,fixed_scale fa x⟩
  rw [p]

#print axioms swap
#print axioms equality_of_gram
#print axioms fixed_scale
#print axioms norm_witness
#print axioms scale_diagonal
#print axioms stable_iff
end Concise.FieldModel.PhaseGrowth
