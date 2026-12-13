import Weights

/-! A single bilinear pairing is used at every output entry. Vanishing on
disjoint supports forces that pairing to act separately at each site. -/
set_option genInjectivity false
set_option maxHeartbeats 2000000
namespace Concise.NativeIncidenceDiagram.SymmetryTest.Six
open Col

structure LocalPairing (p : (Pt → Rat) → (Pt → Rat) → Rat) : Prop where
  add_left : ∀ f h g, p (fun z => f z + h z) g = p f g + p h g
  add_right : ∀ f g h, p f (fun z => g z + h z) = p f g + p f h
  scale_left : ∀ (r : Rat) f g, p (fun z => r * f z) g = r * p f g
  scale_right : ∀ (r : Rat) f g, p f (fun z => r * g z) = p f g * r
  disjoint : ∀ f g, (∀ z, f z = 0 ∨ g z = 0) → p f g = 0

def LocalRule (C : Kernel Pt → Kernel Pt → Kernel Pt) : Prop :=
  ∃ p, LocalPairing p ∧ ∀ A B x y, C A B x y = p (A x) (fun z => B z y)

def basis (z x : Pt) : Rat := if x = z then 1 else 0

variable {p : (Pt → Rat) → (Pt → Rat) → Rat}

/-- A singleton in the first argument isolates the same site in the second. -/
theorem LocalPairing.singleton (h : LocalPairing p) (z : Pt) (g : Pt → Rat) :
    p (basis z) g = p (basis z) (basis z) * g z := by
  let rest := fun x => g x - g z * basis z x
  have vanish : p (basis z) rest = 0 := by
    apply h.disjoint
    intro x
    by_cases eq : x = z
    · right
      simp [rest,basis,eq] <;> grind only
    · left
      simp [basis,eq]
  have split : g = fun x => g z * basis z x + rest x := by
    funext x
    unfold rest
    grind only
  calc
    p (basis z) g = p (basis z) (fun x => g z * basis z x + rest x) :=
      congrArg (p (basis z)) split
    _ = _ := by rw [h.add_right,h.scale_right,vanish]; grind only

/-- The mass at each site equals the pairing of its basis vector with itself. -/
theorem LocalPairing.formula (h : LocalPairing p) (f g : Pt → Rat) :
    p f g = (sites.map (fun z => f z * p (basis z) (basis z) * g z)).sum := by
  let term := fun z x => f z * basis z x
  have split : f = fun x =>
      term (false,a) x + term (false,b) x + term (false,c) x +
      term (true,a) x + term (true,b) x + term (true,c) x := by
    funext x
    rcases x with ⟨s,j⟩
    cases s <;> cases j <;> simp [term,basis] <;> grind only
  refine (congrArg (fun v => p v g) split).trans ?_
  simp [term,h.add_left,h.scale_left,sites,List.sum_cons]
  simp only [h.singleton _ g]
  grind only

private def weightedPairing (w f g : Pt → Rat) :=
  (sites.map (fun z => f z * w z * g z)).sum

private theorem weighted_local (w : Pt → Rat) : LocalPairing (weightedPairing w) := by
  constructor
  · intro f h g
    simp [weightedPairing,sites,List.sum_cons]
    grind only
  · intro f g h
    simp [weightedPairing,sites,List.sum_cons]
    grind only
  · intro r f g
    simp [weightedPairing,sites,List.sum_cons]
    grind only
  · intro r f g
    simp [weightedPairing,sites,List.sum_cons]
    grind only
  · intro f g h
    have zero (z : Pt) : f z * w z * g z = 0 := by
      rcases h z with eq|eq <;> rw [eq] <;> grind only
    simp [weightedPairing,sites,List.sum_cons,zero] <;> grind only

theorem local_iff (C : Kernel Pt → Kernel Pt → Kernel Pt) :
    LocalRule C ↔ ∃ w, C = compose w := by
  constructor
  · rintro ⟨p,h,rule⟩
    refine ⟨fun z => p (basis z) (basis z),?_⟩
    funext A B x y
    exact (rule A B x y).trans (h.formula (A x) (fun z => B z y))
  · rintro ⟨w,rfl⟩
    exact ⟨_,weighted_local w,fun _ _ _ _ => rfl⟩

#print axioms LocalPairing.singleton
#print axioms LocalPairing.formula
#print axioms local_iff
end Concise.NativeIncidenceDiagram.SymmetryTest.Six
