import BranchReachJoin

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

/-- Test the indexed parts one at a time. A positive answer
    invokes the continuation for that part. If every test fails, the
    remaining allowance suffices for the common continuation. -/
theorem branch_reach_scan (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let indexed := fun d (F : (X → X → Prop) → Prop) =>
      ∃ I : X → (X → X → Prop) → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
        (∀ U, F U ↔ ∃ i, I i U) ∧
        ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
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
    let residue := fun b (H : (X → X → Prop) → Prop) (F : (X → X → Prop) → Prop) =>
      ∀ A, H A → ¬ finds b A F
    let throughStage := fun d R h B => ∃ i, within h i ∧ twinReading d R i B
    let stageCost := fun d R h k L => delivers (oneSource d R) (throughStage d R h) k L
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∀ j q h b,
        rpow_at Q e o t j q → rpow_at Q e o t h b → IntrinsicSum Q j h n → ∀ k l, rc_count Q e o k → rc_count Q e o l →
          ∀ H, indexed k H → (∀ A, H A → level q R A) → ∀ i, IntrinsicSum Q l k i →
            ∀ L : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop,
              (∀ A, H A → stageCost d R h l (fun F T => finds b A F → L F T)) →
              stageCost d R h l (fun F T => residue b H F → L F T) →
              stageCost d R h i L := by
  intro equal move stage level stable binary finds indexed blank named
  intro contact appears oneSource raw inquiries agreeable delivers gate siblings bothChildren
  intro twinSteps twinReading within residue throughStage stageCost
  intro t n d two power R r j q h b jq hb sum k l hk hl
  let build := fun z => ∀ m, SameRow Q z m → ∀ H, indexed m H →
    (∀ A, H A → level q R A) → ∀ i, IntrinsicSum Q l m i →
      ∀ L : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop,
        (∀ A, H A → stageCost d R h l (fun F T => finds b A F → L F T)) →
        stageCost d R h l (fun F T => residue b H F → L F T) → stageCost d R h i L
  refine rc_induct hk build ?_ ?_ k am_refl
  · rintro z zo m zm H idx _ i add L _ ⟨V,path,ok⟩
    have mo := am_trans (am_rev zm) zo
    have hm : rc_count Q e o m := rc_null mo
    refine ⟨V,branch_reach_pad w _ _ l i hl (branch_add w hl hm add)
      (branch_lower w hl hm add) V path,?_⟩
    intro F f T eq
    refine ok F f T eq ?_
    intro A a
    obtain ⟨I,_,onto,faith⟩ := idx
    obtain ⟨u,v⟩ := (onto A).mp a
    obtain ⟨hu,low,_⟩ := faith u A v
    exact ((branch_bounds w u hu).1.2 (ro_lt_rows w low am_refl mo)).elim
  intro u z hu prev uz m zm H idx inside i add L hits quiet
  have hm := branch_count_row w (rc_succ hu uz) zm
  have member : ∃ A, H A := by
    obtain ⟨I,full,onto,_⟩ := idx
    obtain ⟨A,a⟩ := full u hu (ro_lt_rows w (roc_next w uz) am_refl zm)
    exact ⟨A,(onto A).mpr ⟨u,a⟩⟩
  obtain ⟨A,a⟩ := member
  obtain ⟨p,hp,pm,rest⟩ := branch_delete w m hm H idx A a
  obtain ⟨v,lp⟩ := (an_group w).reversible.toProbeSum.total l p
  have hv := branch_add w hl hp lp
  have ask : throughStage d R h (fun F => finds b A F) :=
    ⟨h,⟨rpow_count hb,fun lt => ro_strict w lt am_refl⟩,
      (branch_reach_mark w ee back face sq miss turn t n d two power R r j q h b
        jq hb sum A (inside A a)).1⟩
  refine branch_reach_join w ee back face sq miss turn t n d two power R r h v i _ L hv
    ((rc_add_step w pm lp).mp add) ask ?_ ?_
  · obtain ⟨Y,path,ok⟩ := hits A a
    exact ⟨Y,branch_reach_pad w _ _ l v hl hv (branch_lower w hl hp lp) Y path,ok⟩
  refine prev p (rc_injective w uz pm zm) (fun U => H U ∧ ¬ equal A U) rest
    (fun U s => inside U s.1) v lp (fun F T => ¬ finds b A F → L F T) ?_ ?_
  · intro U s
    obtain ⟨Y,path,ok⟩ := hits U s.1
    exact ⟨Y,path,fun F f T eq hit _ => ok F f T eq hit⟩
  obtain ⟨Z,path,ok⟩ := quiet
  refine ⟨Z,path,?_⟩
  intro F f T eq none no
  refine ok F f T eq ?_
  intro U s
  rcases (branch_table_test w ee q R A (inside A a)).2 U (inside U s) with same|apart
  · rintro ⟨V,atU,hit⟩
    exact no ⟨V,(branch_reparent Q e o b A U same V).mpr atU,hit⟩
  exact none U ⟨s,apart⟩

#print axioms branch_reach_scan
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
