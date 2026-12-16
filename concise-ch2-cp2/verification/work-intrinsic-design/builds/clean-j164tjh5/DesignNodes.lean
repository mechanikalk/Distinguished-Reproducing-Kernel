import ClaudeDesign

/- The first row of the change of chart has no zeros on the design.
   For nodes with first entry one this follows from 6 > 2 + 3,
   expressed as an identity in sums of norms. -/
set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 1000000
namespace Concise.ClaudeModel.Design
open Fld RingFast
variable {F : Type} [Fld F]

def first (z : P3 F) := six * z.1 + -(two * z.2.1) + -(three * z.2.2)

theorem phase_gap {x : F} (h : x=𝟘 ∨ x*x†=𝟙) :
    ∃ u : F, u*u† = two + -x + -x† := by
  rcases h with rfl|n
  · obtain ⟨u,hu⟩ := Fld.pyth (𝟙 : F) 𝟙
    refine ⟨u,Eq.trans (show u*u† = 𝟙*𝟙† + 𝟙*𝟙† from hu) ?_⟩
    xring [two]
  refine ⟨𝟙 + -x,?_⟩
  have split : (𝟙 + -x) * (𝟙 + -x)† = 𝟙 + x*x† + -x + -x† := by xring
  rw [split,n]
  rfl

theorem first_unit {x y : F} (hx : x=𝟘 ∨ x*x†=𝟙) (hy : y=𝟘 ∨ y*y†=𝟙) :
    first (𝟙,x,y) ≠ 𝟘 := by
  obtain ⟨u,hu⟩ := phase_gap hx
  obtain ⟨v,hv⟩ := phase_gap hy
  obtain ⟨d,hd⟩ := Fld.pyth u v
  obtain ⟨w,hw⟩ := Fld.pyth d (𝟙 : F)
  obtain ⟨t,ht⟩ := Fld.pyth w v
  have dd : d*d† = u*u† + v*v† := hd
  have ww : w*w† = d*d† + 𝟙*𝟙† := hw
  have tt : t*t† = w*w† + v*v† := ht
  have pos : w*w† + t*t† = first (𝟙,x,y) + (first (𝟙,x,y))† := by
    rw [tt,ww,dd,hu,hv]
    xring [first,six,three,two]
  intro h
  rw [h,cj0,add0] at pos
  have z := (Fld.aniso w t pos).1
  rw [z,zero_mul] at ww
  exact Fld.one_ne_zero (Fld.aniso d 𝟙 ww.symm).2

/- When the first entry vanishes, a phase in the last slot can be
   absorbed by multiplying by its negative conjugate. -/
theorem first_pair {y : F} (h : y*y†=𝟙) : first (𝟘,𝟙,y) ≠ 𝟘 := by
  have unit : (-y†)*(-y†)†=𝟙 := Eq.trans (by xring : (-y†)*(-y†)† = y*y†) h
  have sub : first (𝟘,𝟙,y) * (-y†) = two*y† + three*(y*y†) := by
    xring [first,six,two,three]
  rw [h] at sub
  have eq : first (𝟙,-y†,𝟙) = first (𝟘,𝟙,y)*(-y†) := by
    rw [sub]
    xring [first,six,two,three]
  intro z
  rw [z,zero_mul] at eq
  exact first_unit (.inr unit) (.inr (by xring)) eq

theorem phase_congr {j : F} (hj : j*j = -𝟙) (hc : j† = -j)
    (N : F → (P3 F → F) → F) (f g : P3 F → F)
    (eq : ∀ x, x*x†=𝟙 → N x f = N x g) : ph4 j N f = ph4 j N g := by
  have jj' : j*j† = 𝟙 := by rw [hc,mul_neg,hj,neg_neg]
  have neg : (-j)*(-j)†=𝟙 := Eq.trans (by xring : (-j)*(-j)† = j*j†) jj'
  unfold ph4 fad
  rw [eq 𝟙 (by xring),eq (-𝟙) (by xring),eq j jj',eq (-j) neg]

theorem nodes {j : F} (hj : j*j = -𝟙) (hc : j† = -j) (a b : F) (f g : P3 F → F)
    (ok : ∀ z, first z ≠ 𝟘 → f z = g z) : Lr j a b f = Lr j a b g := by
  have y : first ((𝟘,𝟙,𝟘) : P3 F) ≠ 𝟘 := by
    have eq : -first ((𝟘,𝟙,𝟘) : P3 F) = two := by xring [first,six,two,three]
    intro h
    rw [h,neg_zero] at eq
    exact two_ne eq.symm
  have z : first ((𝟘,𝟘,𝟙) : P3 F) ≠ 𝟘 := by
    have eq : -first ((𝟘,𝟘,𝟙) : P3 F) = three := by xring [first,six,two,three]
    intro h
    rw [h,neg_zero] at eq
    exact three_ne eq.symm
  have e : E1 f = E1 g := by
    unfold E1 fad fpt
    rw [ok (𝟙,𝟘,𝟘) (first_unit (.inl rfl) (.inl rfl)),ok _ y,ok _ z]
  have p : S01 j f = S01 j g :=
    phase_congr hj hc (fun x => fpt (𝟙,x,𝟘)) f g
      (fun x hx => ok _ (first_unit (.inr hx) (.inl rfl)))
  have q : S02 j f = S02 j g :=
    phase_congr hj hc (fun y => fpt (𝟙,𝟘,y)) f g
      (fun y hy => ok _ (first_unit (.inl rfl) (.inr hy)))
  have r : S12 j f = S12 j g :=
    phase_congr hj hc (fun y => fpt (𝟘,𝟙,y)) f g (fun y hy => ok _ (first_pair hy))
  have s : S012 j f = S012 j g := by
    unfold S012
    apply phase_congr hj hc
    intro x hx
    apply phase_congr hj hc
    exact fun y hy => ok _ (first_unit (.inr hx) (.inr hy))
  have m : M6 j a f = M6 j a g := by
    unfold M6 fad fsc
    dsimp only
    rw [e,p,q,r,s]
  unfold Lr D6 fad fsc
  rw [m]

#print axioms first
#print axioms phase_gap
#print axioms first_unit
#print axioms first_pair
#print axioms phase_congr
#print axioms nodes
end Concise.ClaudeModel.Design
