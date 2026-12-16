import ProbeSignal

set_option autoImplicit false
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
variable {τ : Nat → Bool}

variable {X : Type} {fixed S : X → Prop} {lt : X → X → Prop} {d c : X}

/-- The order tests have the same quantifiers as cq_upper, cq_lub and pg_reach.
    They are written here over an arbitrary relation to keep this part independent
    of the geometry and of any external presentation of a field. -/
def pg_bound (fixed : X → Prop) (lt : X → X → Prop) (S : X → Prop) (x : X) :=
  fixed x ∧ ∀ y, S y → ¬ lt x y

def pg_sup (fixed : X → Prop) (lt : X → X → Prop) (S : X → Prop) (x : X) :=
  pg_bound fixed lt S x ∧ ∀ z, pg_bound fixed lt S z → ¬ lt z x

def pg_approach (fixed : X → Prop) (lt : X → X → Prop) (S : X → Prop) (x : X) :=
  pg_bound fixed lt S x ∧ ∀ z, fixed z → lt z x → ∃ y, S y ∧ lt z y

theorem pg_minimal {x : X} (h : pg_approach fixed lt S x) : pg_sup fixed lt S x := by
  refine ⟨h.1,?_⟩
  intro z u l
  obtain ⟨y,sy,zy⟩ := h.2 z u.1 l
  exact u.2 y sy zy

/-- Every observation on the high side supplies a finite witness. For
    leastness one can instead refute any smaller proposed upper bound. -/
theorem pg_tip (dc : lt d c) (fd : fixed d) (cap : pg_bound fixed lt S c)
    (cross : (∃ x, S x ∧ lt d x) ↔ pg_hit τ)
    (cofinal : pg_hit τ → pg_approach fixed lt S c) :
    (pg_sup fixed lt S c ↔ ¬ ¬ pg_hit τ) ∧
    (pg_approach fixed lt S c ↔ pg_hit τ) := by
  refine ⟨⟨?_,?_⟩,⟨fun h => cross.mp (h.2 d fd dc),cofinal⟩⟩
  · intro h no
    exact h.2 d ⟨fd,fun x sx dx => no (cross.mp ⟨x,sx,dx⟩)⟩ dc
  exact fun nn => ⟨cap,fun z u zc => nn fun yes => (pg_minimal (cofinal yes)).2 z u zc⟩

/-- The distinction persists if the endpoint is existentially quantified.
    Only a comparison against the separating row d is required. -/
theorem pg_some_tip (dc : lt d c) (fd : fixed d) (cap : pg_bound fixed lt S c)
    (cross : (∃ x, S x ∧ lt d x) ↔ pg_hit τ)
    (cofinal : pg_hit τ → pg_approach fixed lt S c)
    (low : (¬ pg_hit τ) → pg_approach fixed lt S d)
    (compare : ∀ s, fixed s → lt d s ∨ ¬ lt d s)
    (extend : ∀ s, pg_bound fixed lt S s → (¬ lt d s) → pg_bound fixed lt S d) :
    ((∃ s, pg_sup fixed lt S s) ↔ (¬ pg_hit τ) ∨ ¬ ¬ pg_hit τ) ∧
    ((∃ s, pg_approach fixed lt S s) ↔ (¬ pg_hit τ) ∨ pg_hit τ) := by
  have below : ∀ s, pg_bound fixed lt S s → (¬ lt d s) → ¬ pg_hit τ := by
    intro s h n t
    obtain ⟨x,hx,dx⟩ := cross.mpr t
    exact (extend s h n).2 x hx dx
  constructor
  · constructor
    · rintro ⟨s,h⟩
      rcases compare s h.1.1 with l|n
      · exact .inr (fun no => h.2 d (low no).1 l)
      exact .inl (below s h.1 n)
    rintro (no|nn)
    · exact ⟨d,pg_minimal (low no)⟩
    exact ⟨c,(pg_tip dc fd cap cross cofinal).1.mpr nn⟩
  constructor
  · rintro ⟨s,h⟩
    rcases compare s h.1.1 with l|n
    · exact .inr (cross.mp (h.2 d fd l))
    exact .inl (below s h.1 n)
  rintro (no|yes)
  · exact ⟨d,low no⟩
  exact ⟨c,cofinal yes⟩

#print axioms pg_bound
#print axioms pg_sup
#print axioms pg_approach
#print axioms pg_minimal
#print axioms pg_tip
#print axioms pg_some_tip
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
