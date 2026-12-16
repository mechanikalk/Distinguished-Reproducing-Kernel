import ModSpinAction

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.FieldModel.Modulus
open ClaudeModel ClaudeModel.Fld ClaudeModel.CycleForms PhaseGrowth
variable {F X : Type} [Fld F]

/-- Every directed symmetry is a double application of another
    directed symmetry. Only the comparison table enters the test. -/
def SpinRoots (K : X → X → X) : Prop :=
  ∀ g, Directed K g → ∃ r, Directed K r ∧ ∀ x, r (r x) = g x

/-- All reversing symmetries are conjugate by directed symmetries.
    The intertwining equation states this without choosing inverses. -/
def ConjugateReversals (K : X → X → X) : Prop :=
  ∀ g h, Reversing K g → Reversing K h → ∃ r, Directed K r ∧ ∀ x, r (g x) = h (r x)

theorem spin_inverse {g : Pt F → Pt F} (d : Directed compactPoint g) :
    ∃ r, Directed compactPoint r ∧ ∀ x, r (g x) = x ∧ g (r x) = x := by
  obtain ⟨b,unit,f⟩ := directed_form d
  have inv : b†*b = 𝟙 := (mulC _ _).trans unit
  refine ⟨spin b†,spin_directed (by rw [cjJ,inv]),fun x => ?_⟩
  rw [f,f]
  exact ⟨pair_eq rfl (inv_cancel unit x.2),pair_eq rfl (inv_cancel inv x.2)⟩

theorem spin_roots_iff (F : Type) [Fld F] :
    SpinRoots (compactPoint (F:=F)) ↔ PhaseRoots F := by
  constructor
  · intro roots u unit
    obtain ⟨r,dir,sq⟩ := roots (spin u) (spin_directed unit)
    obtain ⟨b,bb,f⟩ := directed_form dir
    have t := sq pf
    rw [f,f] at t
    have m : b*(b*𝟙) = u*𝟙 := congrArg Prod.snd t
    rw [mul1,mul1] at m
    exact ⟨b,bb,m⟩
  intro roots g dir
  obtain ⟨u,unit,f⟩ := directed_form dir
  obtain ⟨b,bb,sq⟩ := roots u unit
  refine ⟨spin b,spin_directed bb,fun x => ?_⟩
  rw [f]
  exact pair_eq rfl ((mulA b b x.2).symm.trans (congrArg (fun a => a*x.2) sq))

theorem spin_conjugacy (F : Type) [Fld F] :
    SpinRoots (compactPoint (F:=F)) ↔ ConjugateReversals (compactPoint (F:=F)) := by
  apply (spin_roots_iff F).trans
  constructor
  · intro roots g k rg rk
    obtain ⟨u,uu,d⟩ := reversing_form rg
    obtain ⟨v,vv,e⟩ := reversing_form rk
    have ratio : (v*u†)*(v*u†)† = 𝟙 := by
      calc
        _ = (u*u†)*(v*v†) := by fring
        _ = 𝟙 := by rw [uu,vv,mul1]
    obtain ⟨b,bb,sq⟩ := roots _ ratio
    have move : b*u = v*b† := by
      calc
        _ = b*u*(b*b†) := by rw [bb,mul1]
        _ = (b*b)*u*b† := by fring
        _ = v*b† := by rw [sq,mulA v,mulC u† u,uu,mul1]
    refine ⟨spin b,spin_directed bb,fun x => ?_⟩
    rw [d,e]
    refine pair_eq rfl ?_
    change b*(u*x.2†) = v*(b*x.2)†
    rw [← mulA,move,mulA,cjM]
  intro trans u unit
  obtain ⟨r,dir,conj⟩ := trans (reflect 𝟙) (reflect u)
    (spin_reversing (by rw [cj1,mul1])) (spin_reversing unit)
  obtain ⟨b,bb,f⟩ := directed_form dir
  have p := conj pf
  rw [f,f] at p
  have m : b*(𝟙*𝟙†) = u*(b*𝟙)† := congrArg Prod.snd p
  rw [cj1,mul1,mul1] at m
  refine ⟨b,bb,?_⟩
  calc
    b*b = b*(u*b†) := congrArg (fun a => b*a) m
    _ = u*(b*b†) := by fring
    _ = u := by rw [bb,mul1]

/-- The transverse negation is already a directed symmetry. Its
    square root forces the skew unit, hence asymmetry needs no premise. -/
theorem spin_selection (F : Type) [Fld F] :
    ComplexOverFixed F ↔ SpinRoots (compactPoint (F:=F)) :=
  ((spin_roots_iff F).trans (phase_roots_iff F)).symm

theorem spin_joint (F : Type) [Fld F] :
    ComplexOverFixed F ↔ SpinRoots (compactPoint (F:=F)) ∧
      ∃ x y : Pt F, compactPoint x y ≠ compactPoint y x :=
  ⟨fun h => ⟨(spin_selection F).mp h,((asymmetric_iff F).mp h).2⟩,
    fun h => (spin_selection F).mpr h.1⟩

#print axioms SpinRoots
#print axioms ConjugateReversals
#print axioms spin_inverse
#print axioms spin_roots_iff
#print axioms spin_conjugacy
#print axioms spin_selection
#print axioms spin_joint
end Concise.FieldModel.Modulus
