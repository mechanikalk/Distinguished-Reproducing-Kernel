import NativeOutputSolution

/-! A copy of the polar plane that preserves each incidence is
saturated on all nonzero rows and columns if rectangles are forbidden.
Either isolated origin condition can fail independently. -/
set_option genInjectivity false
set_option maxHeartbeats 2000000
namespace Concise.NativeIncidenceDiagram
open NativeSelection NativeCompletedScalarAlgebra
open NativeRelationSelection (orthogonal)
open NativeIncidencePlane (common_of_det)

private theorem flip_polar {x y : Vec 2} (h : orthogonal x y) : orthogonal y x := by
  have he := congrArg star (show 1+overlap x y=0 from h)
  rw [star_add,star_one,NativeReturnObservations.overlap_star,star_zero] at he
  exact he

/-- Translate an arbitrary vector onto the polar line of x along a
fixed dual probe. If the line lay on a single radial, so would all vectors. -/
private theorem independent_neighbor (x y : Vec 2) (hx : x≠zeroVec 2) (hy : y≠zeroVec 2) :
    ∃ z, orthogonal x z ∧ y 0*z 1≠y 1*z 0 := by
  obtain ⟨d,hd⟩ := dual_probe x hx
  have hdx : overlap d x=1 := by rw [← NativeReturnObservations.overlap_star x d,hd,star_one]
  apply Classical.byContradiction
  intro h
  have radial (z : Vec 2) (hz : orthogonal z x) : y 0*z 1=y 1*z 0 :=
    Classical.byContradiction fun hn => h ⟨z,flip_polar hz,hn⟩
  have hd' := radial (smul (-1) d) (by
    unfold orthogonal
    rw [overlap_smul_left,hdx]
    grind only)
  unfold smul at hd'
  have all (z : Vec 2) : y 0*z 1=y 1*z 0 := by
    let a := -1-overlap z x
    have he := radial (NativeShear.add z (smul a d)) (by
      unfold orthogonal
      rw [NativeShear.overlap_add,overlap_smul_left,hdx]
      unfold a
      grind only)
    unfold NativeShear.add smul at he
    grind only
  have h₀ : y 0*1=y 1*0 := all (vec 0 1)
  have h₁ : y 0*0=y 1*1 := all (vec 1 0)
  exact hy (vec_ext _ _ (show y 0=0 by grind only) (show y 1=0 by grind only))

theorem saturated_nonzero {X : Type} {Q : X → X → Prop} (p : Vec 2 → X)
    (hi : ∀ {x y}, p x=p y → x=y) (hbox : ¬ Box Q)
    (lower : ∀ x y, orthogonal x y → Q (p x) (p y)) (x y : Vec 2)
    (hx : x≠zeroVec 2) (hy : y≠zeroVec 2) :
    Q (p x) (p y) ↔ orthogonal x y := by
  refine ⟨fun h => ?_,lower x y⟩
  obtain ⟨z,hz,hd⟩ := independent_neighbor x y hx hy
  obtain ⟨w,hyw,hzw⟩ := common_of_det y z hd
  by_cases he : x=w
  · exact he.symm ▸ flip_polar hyw
  · have hn : y≠z := by
      rintro rfl
      exact hd (by grind only)
    exact False.elim (hbox ⟨p x,p w,p y,p z,fun h' => he (hi h'),fun h' => hn (hi h'),
      h,lower _ _ (flip_polar hyw),lower _ _ hz,lower _ _ (flip_polar hzw)⟩)

theorem saturated {X : Type} {Q : X → X → Prop} (p : Vec 2 → X)
    (hi : ∀ {x y}, p x=p y → x=y) (hbox : ¬ Box Q)
    (hzero : ∀ x, ¬ Q x (p (zeroVec 2))) (rows : ∀ x, ¬ Q (p (zeroVec 2)) x)
    (lower : ∀ x y, orthogonal x y → Q (p x) (p y)) (x y : Vec 2) :
    Q (p x) (p y) ↔ orthogonal x y := by
  refine ⟨fun h => ?_,lower x y⟩
  have hx : x≠zeroVec 2 := fun he => rows _ (he ▸ h)
  have hy : y≠zeroVec 2 := fun he => hzero _ (he ▸ h)
  exact (saturated_nonzero p hi hbox lower x y hx hy).mp h

private theorem zero_row (z : Vec 2) : ¬ orthogonal (zeroVec 2) z := by
  unfold orthogonal
  rw [overlap_zero]
  exact fun h => zero_ne_one (by grind only)

/-- A single new edge from the origin preserves all other requirements.
Transposition gives the independent example for the opposite condition. -/
theorem origin_omissions :
    (∃ Q : Vec 2 → Vec 2 → Prop, ¬ Box Q ∧ (∀ x, ¬ Q x (zeroVec 2)) ∧
      (∀ x y, orthogonal x y → Q x y) ∧ Q (zeroVec 2) anchor ∧
      ¬ orthogonal (zeroVec 2) anchor) ∧
    (∃ Q : Vec 2 → Vec 2 → Prop, ¬ Box Q ∧ (∀ y, ¬ Q (zeroVec 2) y) ∧
      (∀ x y, orthogonal x y → Q x y) ∧ Q anchor (zeroVec 2) ∧
      ¬ orthogonal anchor (zeroVec 2)) := by
  let Q := fun x y : Vec 2 => orthogonal x y ∨ (x=zeroVec 2 ∧ y=anchor)
  have ha : zeroVec 2≠anchor := fun h => zero_ne_one (congrFun h 0)
  have Hz (x : Vec 2) : ¬ Q x (zeroVec 2) :=
    fun h => h.elim (fun h' => zero_row x (flip_polar h')) (fun h' => ha h'.2)
  have H (y : Vec 2) (h : Q (zeroVec 2) y) : y=anchor :=
    (h.resolve_left (zero_row y)).2
  have hb : ¬ Box Q := by
    rintro ⟨x,y,z,w,hxy,hzw,hxz,hyz,hxw,hyw⟩
    have hx : x≠zeroVec 2 := fun h => hzw ((H z (h ▸ hxz)).trans (H w (h ▸ hxw)).symm)
    have hy : y≠zeroVec 2 := fun h => hzw ((H z (h ▸ hyz)).trans (H w (h ▸ hyw)).symm)
    have ho {v u : Vec 2} (h : v≠zeroVec 2) (g : Q v u) : orthogonal v u :=
      g.resolve_right (fun k => h k.1)
    exact (show ¬ 3≤2 by decide) ((box_iff 2).mp
      ⟨x,y,z,w,hxy,hzw,ho hx hxz,ho hy hyz,ho hx hxw,ho hy hyw⟩)
  refine ⟨⟨Q,hb,Hz,fun _ _ h => .inl h,.inr ⟨rfl,rfl⟩,zero_row anchor⟩,
    ⟨fun x y => Q y x,?_,Hz,fun _ _ h => .inl (flip_polar h),.inr ⟨rfl,rfl⟩,
      fun h => zero_row anchor (flip_polar h)⟩⟩
  rintro ⟨x,y,z,w,hxy,hzw,hxz,hyz,hxw,hyw⟩
  exact hb ⟨z,w,x,y,hzw,hxy,hxz,hxw,hyz,hyw⟩

#print axioms saturated_nonzero
#print axioms saturated
#print axioms origin_omissions
end Concise.NativeIncidenceDiagram
