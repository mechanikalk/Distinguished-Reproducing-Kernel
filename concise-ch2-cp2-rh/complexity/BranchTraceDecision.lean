import BranchTraceShort

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q M D P R S T : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c d n t u v x y z : X}

variable {A B U V W : X → X → Prop} {i j k m : X}
variable {F G H : (X → X → Prop) → Prop} {l p q h : X}
variable {Y Z C E : X → X → Prop}

/-- An exact comparison for every domain containing the empty
    marking and all singletons. A decision at smaller height works
    precisely on the contact domains, with room for one product. -/
theorem branch_trace_decision (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e)
    (turn : ∃ I, SameViews Q I ∧ ∀ i j, ReadThrough Q I I i j ↔ Links K i j) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let off := fun _ : X → X → Prop => ¬ Q e e
    let point := fun A => fun V => equal A V
    let basic := fun d R (C : ((X → X → Prop) → Prop) → Prop) =>
      C off ∧ ∀ A, level d R A → C (point A)
    let localCells := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, C F → ∀ i j, ∃ A, level d R A ∧
        ∀ G, C G → (F A ↔ G A) → (W F i j ↔ W G i j)
    let contact := fun (U V : X → X → Prop) => ∃ i j, U i j ∧ V i j
    let appears := fun d R (F : (X → X → Prop) → Prop) T =>
      named T ∧ ∀ A, level d R A → (F A ↔ contact A T)
    let takes := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      localCells d R C W ∧ ∀ F, C F → named (W F)
    let oneSource := fun d R F => binary d R F ∧ ∃ T, appears d R F T
    let flip := fun (A : X → X → Prop) i j => A j i
    let productLayers := fun d R C h W =>
      ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i Z, SameRow Q i o → takes d R C Z → P i Z) →
        (∀ i Z, P i Z → P i (fun F => flip (Z F))) →
        (∀ i j Z, rc_count Q e o i → IntrinsicSum Q i e j → P i Z → P j Z) →
        (∀ i j U V, rc_count Q e o i → IntrinsicSum Q i e j → P i U → P i V →
          P j (fun F => ReadThrough Q (U F) (V F))) → P h W
    let readsExistence := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (Z : ((X → X → Prop) → Prop) → X → X → Prop) i j =>
      ∀ F G, C F → C G → (Z F i j ↔ Z G i j) → (finds d R F ↔ finds d R G)
    let decidesBy := fun d R C h =>
      ∃ k W i j, ¬ ro_less Q e o h k ∧ productLayers d R C k W ∧ readsExistence d R C W i j
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∀ C, basic d R C → (∀ F, C F → binary d R F) →
        ∀ h, rc_count Q e o h →
          (decidesBy d R C h ↔ ¬ ro_less Q e o h n ∨
            (¬ ro_less Q e o h e ∧ ∀ F, C F → oneSource d R F)) := by
  intro equal move stage level stable binary finds blank named off
  intro point basic localCells contact appears takes oneSource flip productLayers readsExistence
  intro decidesBy
  intro t n d two power R r C base inputs h hh
  constructor
  · rintro ⟨k,W,i,j,bound,path,read⟩
    rcases ro_total w (rc_self w hh) (rc_self w (rpow_count power)) with eq|low|high
    · exact .inl (fun lt => ro_strict w lt eq)
    · have hk := (branch_trace_start w ee d R C k W path).1
      have transfer (p : X) (lt : ro_less Q e o h p) : ro_less Q e o k p := by
        rcases ro_total w (rc_self w hk) (rc_self w hh) with same|a|b
        · exact ro_lt_rows w lt (am_rev same) am_refl
        · exact ro_trans w a lt
        exact (bound b).elim
      obtain ⟨_,one,live⟩ := branch_trace_short w ee back face sq miss turn t n d two power
        R r C base inputs k W path i j read (transfer n low)
      exact .inr ⟨fun lt => live (transfer e lt),one⟩
    exact .inl (fun lt => ro_reverse w lt high)
  rintro (room|⟨room,one⟩)
  · obtain ⟨M,_,_,_,_,law⟩ := branch_trace_dual w ee back face sq miss turn t n d two power R r
    obtain ⟨path,_,_,read⟩ := law C inputs
    exact ⟨n,M,e,e,room,path,read⟩
  obtain ⟨_,_,_,_,_,_,_,law⟩ := branch_trace_sharp w ee back face sq miss turn t n d two power R r
  obtain ⟨U,V,i,j,u,v,test⟩ := (law C base inputs).1.mpr one
  have step := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  refine ⟨e,fun F => ReadThrough Q (U F) (V F),i,j,room,?_,?_⟩
  · exact fun _ leaf _ _ join => join o e _ _ (rc_null am_refl) step
      (leaf o _ am_refl u) (leaf o _ am_refl v)
  intro F G f g eq
  exact (test F f).symm.trans (eq.trans (test G g))

#print axioms branch_trace_decision
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
