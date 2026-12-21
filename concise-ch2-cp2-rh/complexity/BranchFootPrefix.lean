import BranchFootInput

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

/-- A positive raw cell fixes the entire requested output. A list of
    such cells may therefore precede a continuation that is correct only
    when the list is silent. The allowances add. -/
theorem branch_foot_prefix (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → (F U ↔ G U)
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let contact := fun (U V : X → X → Prop) => ∃ i j, U i j ∧ V i j
    let appears := fun d R (F : (X → X → Prop) → Prop) T =>
      named T ∧ ∀ A, level d R A → (F A ↔ contact A T)
    let oneSource := fun d R F => binary d R F ∧ ∃ T, appears d R F T
    let raw := fun d R (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ A i j
    let inquiries := fun (C : ((X → X → Prop) → Prop) → Prop)
        (J : (((X → X → Prop) → Prop) → Prop) → Prop) h V =>
      ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i T, rc_count Q e o i → P i (fun _ => T)) →
        (∀ i j B Y Z W, rc_count Q e o i → IntrinsicSum Q i e j → J B → P i Y → P i Z →
          (∀ F, C F → (B F → equal (W F) (Y F)) ∧ (¬ B F → equal (W F) (Z F))) →
          P j W) → P h V
    let agreeable := fun (L : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop) F T =>
      ∀ U, equal T U → L F U
    let delivers := fun C J h L => ∃ V, inquiries C J h V ∧ ∀ F, C F → agreeable L F (V F)
    let gate := fun i j => Q i j ∨ Links K i j
    let twin := fun (U : X → X → Prop) i j => U i j ∨ ReadThrough Q U (Links K) i j
    let represents := fun A B => (blank A ∧ blank B) ∨ ∃ U, root A U ∧ equal B (twin U)
    let siblings := fun (F : (X → X → Prop) → Prop) U => F (ReadThrough Q U U)
    let bothChildren := fun m R F => raw m R (siblings F)
    let twinSteps := fun h (J : (X → X → Prop) → X → X → Prop) =>
      ∀ P : X → ((X → X → Prop) → X → X → Prop) → Prop,
        (∀ i, SameRow Q i o → P i (fun U => U)) →
        (∀ i j A, rc_count Q e o i → IntrinsicSum Q i e j → P i A →
          P j (fun U => ReadThrough gate (A U) (A U))) → P h J
    let twinReading := fun d R i (B : ((X → X → Prop) → Prop) → Prop) =>
      ∃ m J x y, IntrinsicSum Q d d m ∧ twinSteps i J ∧
        ∀ F, oneSource d R F → (J (bothChildren m R F) x y ↔ B F)
    let within := fun d i => rc_count Q e o i ∧ ¬ ro_less Q e o d i
    let throughStage := fun d R h B => ∃ i, within h i ∧ twinReading d R i B
    let stageCost := fun d R h k L => delivers (oneSource d R) (throughStage d R h) k L
    let atGate := fun A i j => ∃ B : X → X → Prop, represents A B ∧ B i j
    let rawSlots := fun k (H : X → X → X → Prop) =>
      (∀ u, rc_count Q e o u → ro_less Q e o u k → ∃ x y, H u x y) ∧
      ∀ u v x y z l, H u x y → H v z l → SameRow Q u v →
        ∀ A, atGate A x y → atGate A z l
    let rawHit := fun k (H : X → X → X → Prop) (B : X → X → Prop) =>
      ∃ u x y, rc_count Q e o u ∧ ro_less Q e o u k ∧ H u x y ∧ B x y
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∀ m, IntrinsicSum Q d d m →
        ∀ V : ((X → X → Prop) → Prop) → X → X → Prop,
          (∀ F G, oneSource d R F → oneSource d R G → sameOn d R F G → equal (V F) (V G)) →
          ∀ b H, rc_count Q e o b → rawSlots b H →
            ∀ i l, rc_count Q e o i → IntrinsicSum Q i b l →
              stageCost d R o i (fun F T => ¬ rawHit b H (bothChildren m R F) → equal (V F) T) →
              stageCost d R o l (fun F T => equal (V F) T) := by
  intro equal move stage level stable binary sameOn blank named root
  intro contact appears oneSource raw inquiries agreeable delivers gate twin represents
  intro siblings bothChildren twinSteps twinReading within throughStage stageCost atGate rawSlots rawHit
  intro t n d two power R r m dbl V stableV b H hb slots i l hi total quiet
  let ready := fun (L : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop) =>
    ∀ x y, ∃ T, ∀ F, oneSource d R F → bothChildren m R F x y → agreeable L F T
  let build := fun k => rawSlots k H → ∀ s, IntrinsicSum Q i k s → ∀ L, ready L →
    stageCost d R o i (fun F T => ¬ rawHit k H (bothChildren m R F) → L F T) →
    stageCost d R o s L
  have run : build b := by
    refine rc_induct hb build ?_ ?_
    · rintro k zero _ s add L _ ⟨Z,path,out⟩
      have hk : rc_count Q e o k := rc_null zero
      refine ⟨Z,branch_reach_pad w _ _ i s hi (branch_add w hi hk add)
        (branch_lower w hi hk add) Z path,?_⟩
      intro F f U eq
      refine out F f U eq ?_
      rintro ⟨u,_,_,hu,lt,_⟩
      exact (branch_bounds w u hu).1.2 (ro_lt_rows w lt am_refl zero)
    rintro k a hk prev step list s add L hits ⟨Z,path,out⟩
    have up := roc_next w step
    have lower : rawSlots k H := ⟨fun u hu lt => list.1 u hu (ro_trans w lt up),list.2⟩
    obtain ⟨x,y,xy⟩ := list.1 k hk up
    let B := fun F => bothChildren m R F x y
    have ask : throughStage d R o B :=
      ⟨o,⟨rc_null am_refl,fun lt => ro_strict w lt am_refl⟩,m,fun U => U,x,y,dbl,
        fun _ start _ => start o am_refl,fun _ _ => Iff.rfl⟩
    obtain ⟨p,ip⟩ := (an_group w).reversible.toProbeSum.total i k
    have hp := branch_add w hi hk ip
    refine branch_reach_join w ee back face sq miss turn t n d two power R r o p s B L
      hp ((rc_add_step w step ip).mp add) ask ?_ ?_
    · obtain ⟨T,answer⟩ := hits x y
      exact ⟨fun _ => T,fun _ leaf _ => leaf p T hp,
        fun F f U eq hit => answer F f hit U eq⟩
    refine prev lower p ip (fun F T => ¬ B F → L F T) ?_ ⟨Z,path,?_⟩
    · intro u v
      obtain ⟨T,answer⟩ := hits u v
      exact ⟨T,fun F f hit U eq _ => answer F f hit U eq⟩
    intro F f U eq early missed
    refine out F f U eq ?_
    rintro ⟨u,z,v,hu,lt,mark,hit⟩
    rcases branch_cut_successor w hk step hu lt with low|same
    · exact early ⟨u,z,v,hu,low,mark,hit⟩
    have rep := branch_twin_input w ee back face sq miss turn t n d two power R r m dbl F f
    have law := branch_relay_literal w ee face sq miss turn _ _ rep x y
    exact missed (law.2.mpr (list.2 u k z v x y mark xy same _ ⟨_,rep,hit⟩))
  refine run slots l total (fun F T => equal (V F) T) ?_ quiet
  intro x y
  let T := fun u v => ∃ G, oneSource d R G ∧ bothChildren m R G x y ∧ V G u v
  refine ⟨T,?_⟩
  intro F f hit U eq u v
  refine Iff.trans ?_ (eq u v)
  refine ⟨fun p => ⟨F,f,hit,p⟩,?_⟩
  rintro ⟨G,g,other,p⟩
  have same := branch_foot_shared w ee back face sq miss turn t n d two power R r
    m dbl x y F G f g hit other
  exact (stableV F G f g same u v).mpr p

#print axioms branch_foot_prefix
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
