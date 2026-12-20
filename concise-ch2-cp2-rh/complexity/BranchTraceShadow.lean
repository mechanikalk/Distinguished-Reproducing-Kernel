import BranchTraceHeight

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

/-- Follow just the positive contacts of the empty input.
    A leaf needs one parent there. This constructs a comparison
    on all markings even when the factors are supplied on a smaller domain. -/
theorem branch_trace_shadow (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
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
    let takes := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      localCells d R C W ∧ ∀ F, C F → named (W F)
    let flip := fun (A : X → X → Prop) i j => A j i
    let productLayers := fun d R C h W =>
      ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i Z, SameRow Q i o → takes d R C Z → P i Z) →
        (∀ i Z, P i Z → P i (fun F => flip (Z F))) →
        (∀ i j Z, rc_count Q e o i → IntrinsicSum Q i e j → P i Z → P j Z) →
        (∀ i j U V, rc_count Q e o i → IntrinsicSum Q i e j → P i U → P i V →
          P j (fun F => ReadThrough Q (U F) (V F))) → P h W
    let fixedAt := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) A =>
      ∀ F G, binary d R F → binary d R G → (F A ↔ G A) → equal (W F) (W G)
    let initial := fun d R W => ∃ A, level d R A ∧ fixedAt d R W A
    let combines := fun d R (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G →
        equal (Y F) (Y G) → equal (Z F) (Z G) → equal (V F) (V G)
    let layers := fun d R h W =>
      ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i Y, SameRow Q i o → initial d R Y → P i Y) →
        (∀ i j Y Z V, rc_count Q e o i → IntrinsicSum Q i e j →
          combines d R Y Z V → P i Y → P i Z → P j V) → P h W
    let shadow := fun d R (W V : ((X → X → Prop) → Prop) → X → X → Prop) =>
      V off e e ∧ ∀ F, binary d R F → V F e e →
        ∀ A, level d R A → F A → equal (W off) (W (point A))
    ∀ d R C, basic d R C →
      ∀ h W, productLayers d R C h W → named (W off) ∧
        (SameViews Q (W off) → ∃ V, layers d R h V ∧ shadow d R W V) := by
  intro equal move stage level stable binary blank named off point
  intro basic localCells takes flip productLayers fixedAt initial combines layers shadow
  intro d R C base h W path
  refine path (fun i Z => named (Z off) ∧ (SameViews Q (Z off) →
    ∃ V, layers d R i V ∧ shadow d R Z V)) ?_ ?_ ?_ ?_
  · intro i Z io ok
    refine ⟨ok.2 off base.1,?_⟩
    intro live
    obtain ⟨⟨j,hit⟩,pin⟩ := branch_identify w ee live
    obtain ⟨B,b,read⟩ := ok.1 off base.1 e j
    let V := fun (F : (X → X → Prop) → Prop) (_ _ : X) => ¬ F B
    refine ⟨V,fun _ leaf _ => leaf i V io ⟨B,b,?_⟩,fun p => p ee,?_⟩
    · intro F G _ _ same _ _
      exact ⟨fun no p => no (same.mpr p),fun no p => no (same.mp p)⟩
    intro F f quiet A a x
    have c := base.2 A a
    have same : off B ↔ point A B :=
      ⟨fun p => (p ee).elim,fun ab => (quiet ((f.1 A B ab).mp x)).elim⟩
    have entry := (read _ c same).mp hit
    exact (pin e j hit _ ((ok.2 _ c).resolve_right (fun no => no e j entry))).mp entry
  · rintro i Z ⟨z,ih⟩
    have rev := (branch_trace_named w ee _ _ z z).2.2
    refine ⟨rev.1,?_⟩
    intro v
    obtain ⟨V,y,hit,read⟩ := ih (rev.2.mp v)
    exact ⟨V,y,hit,fun F f p A a x u k => read F f p A a x k u⟩
  · rintro i j Z hi step ⟨z,ih⟩
    refine ⟨z,?_⟩
    intro v
    obtain ⟨V,y,read⟩ := ih v
    exact ⟨V,fun P leaf join => join i j V V V hi step (fun _ _ _ _ eq _ => eq)
      (y P leaf join) (y P leaf join),read⟩
  rintro i j A B hi step ⟨a,left⟩ ⟨b,right⟩
  have prod := branch_trace_named w ee _ _ a b
  refine ⟨prod.1,?_⟩
  intro v
  obtain ⟨u,r⟩ := prod.2.1.mp v
  obtain ⟨U,l,x,first⟩ := left u
  obtain ⟨V,s,y,second⟩ := right r
  let Z := fun (F : (X → X → Prop) → Prop) (_ _ : X) => U F e e ∧ V F e e
  refine ⟨Z,fun P leaf join => join i j U V Z hi step ?_ (l P leaf join) (s P leaf join),⟨x,y⟩,?_⟩
  · intro F G _ _ p q _ _
    exact ⟨fun k => ⟨(p e e).mp k.1,(q e e).mp k.2⟩,fun k => ⟨(p e e).mpr k.1,(q e e).mpr k.2⟩⟩
  intro F f hit D d x
  exact branch_product_congr (Q:=Q) (first F f hit.1 D d x) (second F f hit.2 D d x)

#print axioms branch_trace_shadow
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
