import NativePolarSaturation
import NativePolarPencils

/-! A covering correspondence that carries polar incidences cannot
split one label over two points. Two neighbors would give a rectangle. -/
set_option genInjectivity false
namespace Concise.NativeIncidenceDiagram
open NativeSelection NativeCompletedScalarAlgebra
open NativeRelationSelection (orthogonal)
open NativeIncidencePlane (common_of_det)
variable {X : Type} {Q : X → X → Prop}

theorem polar_neighbors (v : Vec 2) (hv : v≠zeroVec 2) :
    ∃ a b, a≠b ∧ orthogonal v a ∧ orthogonal v b := by
  obtain ⟨q,hq⟩ : ∃ q : Vec 2, v 0*q 1≠v 1*q 0 := by
    by_cases h : v 0=0
    · refine ⟨vec 1 0,?_⟩
      change v 0*0≠v 1*1
      exact fun he => hv (vec_ext _ _ h (show v 1=0 by grind only))
    · refine ⟨vec 0 1,?_⟩
      change v 0*1≠v 1*0
      grind only
  obtain ⟨a,ha,hqa⟩ := common_of_det v q hq
  obtain ⟨b,hb,hqb⟩ := common_of_det v (smul (-1) q) (by unfold smul; grind only)
  refine ⟨a,b,?_,ha,hb⟩
  rintro rfl
  unfold orthogonal at hqa hqb
  rw [overlap_smul_left] at hqb
  exact NativeCauchyScalars.two_ne_zero (by grind only)

theorem polar_cover (G : Vec 2 → X → Prop)
    (allVec : ∀ v, ∃ x, G v x) (allPoints : ∀ x, ∃ v, G v x)
    (separate : ∀ v w x, G v x → G w x → v=w)
    (zero : ∀ o, G (zeroVec 2) o →
      (∀ x, ¬ Q x o) ∧ (∀ x, ¬ Q o x) ∧ (∀ z, G (zeroVec 2) z → z=o))
    (lower : ∀ v w x y, G v x → G w y → orthogonal v w → Q x y)
    (hbox : ¬ Box Q) :
    ∃ r : Relabel (@orthogonal 2) Q, ∀ v x, G v x ↔ x=r.send v := by
  let p := fun v => Classical.choose (allVec v)
  have hp (v) : G v (p v) := Classical.choose_spec (allVec v)
  have hi {v w} (h : p v=p w) : v=w := separate _ _ _ (h ▸ hp v) (hp w)
  have graph (v x) (h : G v x) : x=p v := by
    by_cases he : v=zeroVec 2
    · subst v
      exact (zero _ (hp _)).2.2 _ h
    obtain ⟨a,b,hn,ha,hb⟩ := polar_neighbors v he
    apply Classical.byContradiction
    intro hx
    exact hbox ⟨x,p v,p a,p b,hx,fun hw => hn (hi hw),lower _ _ _ _ h (hp _) ha,
      lower _ _ _ _ (hp _) (hp _) ha,lower _ _ _ _ h (hp _) hb,lower _ _ _ _ (hp _) (hp _) hb⟩
  obtain ⟨hz,hr,_⟩ := zero _ (hp _)
  have hs := saturated p hi hbox hz hr (fun v w => lower v w _ _ (hp v) (hp w))
  refine ⟨⟨p,hi,?_,fun v w => (hs v w).symm⟩,fun v x => ⟨graph v x,?_⟩⟩
  · intro x
    obtain ⟨v,hv⟩ := allPoints x
    exact ⟨v,(graph v x hv).symm⟩
  · intro he
    exact he.symm ▸ hp v

#print axioms polar_neighbors
#print axioms polar_cover
end Concise.NativeIncidenceDiagram
