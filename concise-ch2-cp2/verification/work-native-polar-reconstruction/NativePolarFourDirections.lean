import NativePolarLimitTest

/-! Four directions suffice for separation and the first three for
coverage. They are fixed Gaussian directions, and each complete pencil
is tested over the full scalar carrier. -/
set_option genInjectivity false
set_option maxHeartbeats 3000000
namespace Concise.NativeIncidenceDiagram
open NativeSelection NativeCompletedScalarAlgebra
open NativeRelationSelection (orthogonal)
open NativeIncidencePlane (common_of_det)
variable {X : Type} {Q : X → X → Prop} {p : Vec 2 → X}

def threeDirections (t : Scalar) := t=0 ∨ t=1 ∨ t=2

def fourDirections (t : Scalar) := threeDirections t ∨ t=3

def pencilPoint (t a : Scalar) : Vec 2 := vec a (a*star t)

/-- Each row selects at most one parameter in each of four pencils. -/
def UniqueHits (Q : X → X → Prop) (p : Vec 2 → X) :=
  ∀ z t, fourDirections t → ∀ a b,
    Q z (p (pencilPoint t a)) → Q z (p (pencilPoint t b)) → a=b

/-- Each nonorigin row meets two of the first three pencils. -/
def TwoHits (Q : X → X → Prop) (p : Vec 2 → X) :=
  ∀ z, z≠p (zeroVec 2) → ∃ t u, threeDirections t ∧ threeDirections u ∧ t≠u ∧
    ∃ a b, Q z (p (pencilPoint t a)) ∧ Q z (p (pencilPoint u b))

private def project (x : Vec 2) (t : Scalar) := x 0+x 1*t

private theorem hit (x : Vec 2) (t a : Scalar) :
    orthogonal x (pencilPoint t a) ↔ 1+project x t*star a=0 := by
  unfold orthogonal
  rw [overlap_two]
  change 1+(x 0*star a+x 1*star (a*star t))=0 ↔ _
  rw [star_mul,star_involutive]
  unfold project
  constructor <;> intro h <;> grind only

private theorem exists_hit (x : Vec 2) (t : Scalar) (h : project x t≠0) :
    ∃ a, orthogonal x (pencilPoint t a) := by
  have hm := show project x t*(project x t)⁻¹=1 from NativeCauchyScalarInverse.mul_inverse_cancel _ h
  refine ⟨star (-(project x t)⁻¹),(hit _ _ _).mpr ?_⟩
  rw [star_involutive]
  grind only

private theorem two_directions (x : Vec 2) (hx : x≠zeroVec 2) :
    ∃ t u, threeDirections t ∧ threeDirections u ∧ t≠u ∧
      ∃ a b, orthogonal x (pencilPoint t a) ∧ orthogonal x (pencilPoint u b) := by
  have hn : ¬ (x 0=0 ∧ x 1=0) := fun h => hx (vec_ext _ _ h.1 h.2)
  obtain ⟨t,u,ht,hu,htu,ha,hb⟩ :
      ∃ t u, threeDirections t ∧ threeDirections u ∧ t≠u ∧ project x t≠0 ∧ project x u≠0 := by
    by_cases h₀ : project x 0=0
    · refine ⟨1,2,.inr (.inl rfl),.inr (.inr rfl),?_,?_,?_⟩
      all_goals unfold project at *; grind only
    by_cases h₁ : project x 1=0
    · refine ⟨0,2,.inl rfl,.inr (.inr rfl),?_,h₀,?_⟩
      all_goals unfold project at *; grind only
    exact ⟨0,1,.inl rfl,.inr (.inl rfl),zero_ne_one,h₀,h₁⟩
  obtain ⟨a,ha⟩ := exists_hit x t ha
  obtain ⟨b,hb⟩ := exists_hit x u hb
  exact ⟨t,u,ht,hu,htu,a,b,ha,hb⟩

private theorem separate (x y : Vec 2) (hx : x≠zeroVec 2) (hy : y≠zeroVec 2)
    (h : ∀ t, fourDirections t → project x t=0 ∨ project y t=0 ∨ project x t=project y t) :
    x=y := by
  have h₀ := h 0 (.inl (.inl rfl))
  have h₁ := h 1 (.inl (.inr (.inl rfl)))
  have h₂ := h 2 (.inl (.inr (.inr rfl)))
  have h₃ := h 3 (.inr rfl)
  have nx : ¬ (x 0=0 ∧ x 1=0) := fun he => hx (vec_ext _ _ he.1 he.2)
  have ny : ¬ (y 0=0 ∧ y 1=0) := fun he => hy (vec_ext _ _ he.1 he.2)
  unfold project at h₀ h₁ h₂ h₃
  have he : x 0=y 0 ∧ x 1=y 1 := by grind only
  exact vec_ext _ _ he.1 he.2

private theorem zero_of_image (h : PolarLimits Q p) (x : Vec 2)
    (hx : p x=p (zeroVec 2)) : x=zeroVec 2 := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨_,_,_,_,_,_,_,ha,_⟩ := two_directions x hn
  exact h.row _ (hx ▸ h.carries _ _ ha)

theorem PolarLimits.injective (h : PolarLimits Q p) (hu : UniqueHits Q p)
    {x y : Vec 2} (he : p x=p y) : x=y := by
  by_cases hx : x=zeroVec 2
  · subst x
    exact (zero_of_image h _ he.symm).symm
  by_cases hy : y=zeroVec 2
  · subst y
    exact zero_of_image h _ he
  apply separate x y hx hy
  intro t ht
  by_cases hx' : project x t=0
  · exact .inl hx'
  by_cases hy' : project y t=0
  · exact .inr (.inl hy')
  obtain ⟨a,ha⟩ := exists_hit x t hx'
  obtain ⟨b,hb⟩ := exists_hit y t hy'
  have hab := hu (p y) t ht a b (he ▸ h.carries _ _ ha) (h.carries _ _ hb)
  subst b
  rw [hit] at ha hb
  exact .inr (.inr (by grind only))

private theorem flip_hit {x y : Vec 2} (h : orthogonal x y) : orthogonal y x := by
  have he := congrArg star (show 1+overlap x y=0 from h)
  rw [star_add,star_one,NativeReturnObservations.overlap_star,star_zero] at he
  exact he

theorem PolarLimits.onto (h : PolarLimits Q p) (hu : UniqueHits Q p)
    (hc : TwoHits Q p) (z : X) : ∃ x, p x=z := by
  by_cases hz : z=p (zeroVec 2)
  · exact ⟨_,hz.symm⟩
  obtain ⟨t,u,_,_,htu,a,b,ha,hb⟩ := hc z hz
  have nz {r c : Scalar} (hr : Q z (p (pencilPoint r c))) : c≠0 := by
    rintro rfl
    have he : pencilPoint r 0=zeroVec 2 :=
      vec_ext _ _ rfl (show 0*star r=0 by grind only)
    exact h.column _ (he ▸ hr)
  have ha' := nz ha
  have hb' := nz hb
  have hn : star u-star t≠0 := by
    intro he
    have ht : star t=star u := by grind only
    exact htu ((star_involutive t).symm.trans ((congrArg star ht).trans (star_involutive u)))
  have hd : (pencilPoint t a) 0*(pencilPoint u b) 1≠(pencilPoint t a) 1*(pencilPoint u b) 0 := by
    have hab : a*b≠0 := fun he => ((mul_eq_zero_iff _ _).mp he).elim ha' hb'
    have hf : a*b*(star u-star t)≠0 := fun he => ((mul_eq_zero_iff _ _).mp he).elim hab hn
    change a*(b*star u)≠a*star t*b
    grind only
  obtain ⟨x,hx,hy⟩ := common_of_det _ _ hd
  refine ⟨x,?_⟩
  apply Classical.byContradiction
  intro he
  have ne : p (pencilPoint t a)≠p (pencilPoint u b) := by
    intro eq
    have ht := h.injective hu eq
    rw [ht] at hd
    exact hd (by grind only)
  exact h.noBox ⟨p x,z,_,_,he,ne,h.carries _ _ (flip_hit hx),ha,h.carries _ _ (flip_hit hy),hb⟩

theorem Relabel.uniqueHits (l : Relabel (@orthogonal 2) Q) : UniqueHits Q l.send := by
  intro z t _ a b ha hb
  obtain ⟨x,rfl⟩ := l.onto z
  have h₁ := (hit _ _ _).mp ((l.respects _ _).mpr ha)
  have h₂ := (hit _ _ _).mp ((l.respects _ _).mpr hb)
  have he : star a=star b := by grind only
  exact (star_involutive a).symm.trans ((congrArg star he).trans (star_involutive b))

theorem Relabel.twoHits (l : Relabel (@orthogonal 2) Q) : TwoHits Q l.send := by
  intro z hz
  obtain ⟨x,rfl⟩ := l.onto z
  obtain ⟨t,u,ht,hu,htu,a,b,ha,hb⟩ := two_directions x (fun he => hz (congrArg l.send he))
  exact ⟨t,u,ht,hu,htu,a,b,(l.respects _ _).mp ha,(l.respects _ _).mp hb⟩

theorem polar_four_directions (Q : X → X → Prop) (p : Vec 2 → X) :
    (∃ l : Relabel (@orthogonal 2) Q, l.send=p) ↔
      PolarLimits Q p ∧ UniqueHits Q p ∧ TwoHits Q p := by
  constructor
  · rintro ⟨l,rfl⟩
    exact ⟨l.polarLimits,l.uniqueHits,l.twoHits⟩
  · rintro ⟨h,hu,hc⟩
    exact ⟨h.relabel (h.injective hu) (h.onto hu hc),rfl⟩

#print axioms PolarLimits.injective
#print axioms PolarLimits.onto
#print axioms Relabel.uniqueHits
#print axioms Relabel.twoHits
#print axioms polar_four_directions
end Concise.NativeIncidenceDiagram
