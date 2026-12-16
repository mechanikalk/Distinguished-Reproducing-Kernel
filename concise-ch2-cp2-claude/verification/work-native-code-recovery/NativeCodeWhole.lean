import NativeProfileSolution

/-! A state determines its kernel. Exact return means equality of
the extracted data. Agreement of symmetry groups is a separate test.
Factorization is stated by logical equivalence to avoid equality of
predicates. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
namespace Whole
variable {S D X V W I : Type}

def Exact (extract : S → D) (step : S → S) := ∀ s, extract (step s)=extract s

def action (extract : S → D) (step : S → S) (s : S) := (extract (step s),step s)

theorem returns {extract : S → D} {step : S → S} (h : Exact extract step) (s : S) :
    action extract step s=(extract s,step s) := congrArg (fun d => (d,step s)) (h s)

/-- An injective state description would freeze the state. -/
theorem stationary {extract : S → D} {step : S → S} (h : Exact extract step)
    (faithful : ∀ s t, extract s=extract t → s=t) (s : S) : step s=s :=
  faithful _ _ (h s)

/-- A complete invariant separates exactly the chosen classes of presentations. -/
def Complete (extract : S → D) (same : S → S → Prop) :=
  ∀ s t, extract s=extract t ↔ same s t

def Invariant (same : S → S → Prop) (P : S → I → Prop) :=
  ∀ s t, same s t → ∀ j, P s j ↔ P t j

def Reads (extract : S → D) (P : S → I → Prop) :=
  ∃ test : D → I → Prop, ∀ s j, P s j ↔ test (extract s) j

theorem Complete.descent {extract : S → D} {same : S → S → Prop}
    (h : Complete extract same) (P : S → I → Prop) :
    Invariant same P ↔ Reads extract P := by
  constructor
  · intro inv
    refine ⟨fun d j => ∃ t, extract t=d ∧ P t j,fun s j => ⟨fun p => ⟨s,rfl,p⟩,?_⟩⟩
    rintro ⟨t,eq,p⟩
    exact (inv t s ((h t s).mp eq) j).mp p
  · rintro ⟨test,hp⟩ s t rel j
    exact (hp s j).trans (by rw [(h s t).mpr rel]; exact (hp t j).symm)

theorem Complete.return_all {extract : S → D} {same : S → S → Prop}
    {step : S → S} (h : Complete extract same) (g : Exact extract step)
    (P : S → I → Prop) (inv : Invariant same P) (s : S) (j : I) :
    P (step s) j ↔ P s j :=
  inv _ _ ((h _ _).mp (g s)) j

def Preserves (K : X → X → V) (g : X → X) := ∀ x y, K (g x) (g y)=K x y

structure Symmetry (K : X → X → V) (g : X → X) : Prop where
  preserves : Preserves K g
  inj : ∀ {x y}, g x=g y → x=y
  onto : ∀ y, ∃ x, g x=y

theorem recode (K : X → X → V) (d : V → W) (faithful : ∀ x y, d x=d y → x=y)
    (g : X → X) : Symmetry (fun x y => d (K x y)) g ↔ Symmetry K g :=
  ⟨fun h => ⟨fun x y => faithful _ _ (h.preserves x y),h.inj,h.onto⟩,
   fun h => ⟨fun x y => congrArg d (h.preserves x y),h.inj,h.onto⟩⟩

/-- A rule readable from the unmarked table must be transported by
every table symmetry. A single selected output then commutes with all
of them. This conclusion requires invariance of the rule itself. -/
def Natural (K : X → X → V) (rule : X → X → Prop) :=
  ∀ g, Symmetry K g → ∀ x y, rule x y → rule (g x) (g y)

theorem central_iff (K : X → X → V) (step : X → X) :
    Natural K (fun x y => step x=y) ↔
      ∀ g, Symmetry K g → ∀ x, step (g x)=g (step x) :=
  ⟨fun h g hg x => h g hg x _ rfl,fun h g hg x _ eq => (h g hg x).trans (congrArg g eq)⟩

def Rule (K : X → X → V) (r : V → V → V → Prop) (x y : X) :=
  r (K x x) (K x y) (K y y)

theorem rule_natural (K : X → X → V) (r : V → V → V → Prop) :
    Natural K (Rule K r) := by
  intro g hg x y test
  unfold Rule
  rw [hg.preserves,hg.preserves,hg.preserves]
  exact test

theorem rule_exact {K : X → X → V} {r : V → V → V → Prop} {step : X → X}
    (law : ∀ x y, Rule K r x y ↔ y=step x) :
    ∀ g, Symmetry K g → ∀ x, step (g x)=g (step x) :=
  fun g hg x => ((law _ _).mp
    (rule_natural K r g hg x _ ((law x _).mpr rfl))).symm

#print axioms stationary
#print axioms Complete.descent
#print axioms recode
#print axioms central_iff
#print axioms rule_exact
end Whole
end Concise.NativeIncidenceDiagram.LocalBook.Profile
