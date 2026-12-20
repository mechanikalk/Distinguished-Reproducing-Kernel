import BranchRateFirst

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

/-- After the first transfer, checking a complete pattern on
    one selected child per parent fits the available allowances. The
    second transfer then forces room for the entire earlier level.
    Adding the resulting allowances to themselves covers this level. -/
theorem branch_rate_next (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let admissibleAnswers := fun m S (H : (X → X → Prop) → Prop) =>
      (∀ A B, level m S A → equal A B → (H A ↔ H B)) ∧
      ∀ A, level m S A → H A ∨ ¬ H A
    let legal := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
      (∀ F, binary d R F → admissibleAnswers m S (V F)) ∧
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → sameOn m S (V F) (V G)
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let derives := fun d R (Y Z : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) → equal (Z F) (Z G)
    let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
    let target := fun S i j u v =>
      ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
    let forbid := fun d R (F : (X → X → Prop) → Prop) j =>
      level d R (target Q e j) ∧ ¬ F (target Q e j)
    let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
    let exclusions := fun d R F => avoids (forbid d R F)
    let rule := fun d (pick : (X → X → Prop) → ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ R F, SameViews Q R → binary d R F →
        level d R (pick R F) ∧ (F (pick R F) ↔ finds d R F) ∧
        ∀ S G, equal R S → binary d S G → sameOn d R F G → equal (pick R F) (pick S G)
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let enlarge := fun (C : (((X → X → Prop) → Prop) → Prop)) (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) (V W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      S W ∨ ∀ F G, C F → C G → equal (V F) (V G) → equal (W F) (W G)
    let mix := fun (C : (((X → X → Prop) → Prop) → Prop)) (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, C F → C G → equal (Y F) (Y G) → equal (Z F) (Z G) → equal (V F) (V G)
    let probe := fun (C : (((X → X → Prop) → Prop) → Prop)) (M : (((X → X → Prop) → Prop) → X → X → Prop)) (B : (((X → X → Prop) → Prop) → Prop)) =>
      (∀ F, C F → B F ∨ ¬ B F) ∧
      ∀ F G, C F → C G → equal (M F) (M G) → (B F ↔ B G)
    let routes := fun (C B : (((X → X → Prop) → Prop) → Prop)) (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F, C F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))
    let fresh := fun (C : (((X → X → Prop) → Prop) → Prop)) (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      (∀ F, C F → named (W F)) ∧
      ∀ F, C F → ∀ i j, ∃ M, S M ∧
        ∀ G, C G → equal (M F) (M G) → (W F i j ↔ W G i j)
    let flexible := fun k h C L W =>
      ∀ P : X → X → (((X → X → Prop) → Prop) → Prop) → ((((X → X → Prop) → Prop) → X → X → Prop) → Prop) → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i a D S T, rc_count Q e o i → rc_count Q e o a → P i a D S (fun _ => T)) →
        (∀ i a D S V U, fresh D S V → P i a D (enlarge D S V) U → P i a D S U) →
        (∀ i j a D (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) Y Z V U,
          rc_count Q e o i → IntrinsicSum Q i e j →
          S Y → S Z → mix D Y Z V → P i a D (enlarge D S V) U → P j a D S U) →
        (∀ i j a b (D : (((X → X → Prop) → Prop) → Prop)) (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) M B Y Z V,
          rc_count Q e o i → IntrinsicSum Q i e j →
          rc_count Q e o a → IntrinsicSum Q a e b →
          S M → probe D M B →
          P i a (fun F => D F ∧ B F) S Y → P i a (fun F => D F ∧ ¬ B F) S Z →
          routes D B Y Z V → P j b D S V) → P k h C L W
    let cells := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → ∀ i j, ∃ A, level d R A ∧
        ∀ G, binary d R G → (F A ↔ G A) → (W F i j ↔ W G i j)
    let supplied := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → named (W F)
    let offers := fun d R W => ∃ V, supplied d R V ∧ cells d R V ∧ derives d R V W
    let pathAt := fun d R k h Y => flexible k h (binary d R) (offers d R) Y
    let serves := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F, binary d R F → level m S (W F) ∧ (finds m S (V F) → V F (W F))
    let solvesAt := fun d R m S k h V =>
      ∃ W, pathAt d R k h W ∧ serves d R m S V W
    let reads := fun d R (M : (((X → X → Prop) → Prop) → X → X → Prop)) (B : ((X → X → Prop) → Prop) → Prop) =>
      (∀ F, binary d R F → B F ∨ ¬ B F) ∧
      ∀ F G, binary d R F → binary d R G → equal (M F) (M G) → (B F ↔ B G)
    let checksGiven := fun d R m S k h (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
      ∀ A, level m S A → ∃ Y, pathAt d R k h Y ∧ reads d R Y (fun F => V F A)
    let retains := fun d R (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → equal (W F) (W G) → sameOn d R F G
    let completeAt := fun d R k h =>
      ∃ Y, pathAt d R k h Y ∧ retains d R Y
    let prices := fun n d p m R =>
      checksGiven d R m R e e (exclusions d R) ∧
      solvesAt d R m R p n (exclusions d R) ∧
      (∀ k h, solvesAt d R m R k h (exclusions d R) →
        ¬ ro_less Q e o k p ∧ ¬ ro_less Q e o h n) ∧
      completeAt d R d d ∧
      ∀ k h, completeAt d R k h → ¬ ro_less Q e o k d ∧ ¬ ro_less Q e o h d
    let room := fun (B : X → X → Prop) i j =>
      ∃ k h, rc_count Q e o k ∧ rc_count Q e o h ∧ B k h ∧
        ¬ ro_less Q e o k i ∧ ¬ ro_less Q e o h j
    let checkIn := fun d R m S V (B : X → X → Prop) =>
      ∃ k h, rc_count Q e o k ∧ rc_count Q e o h ∧ B k h ∧ checksGiven d R m S k h V
    let solveIn := fun d R m S V (B : X → X → Prop) =>
      ∃ k h, rc_count Q e o k ∧ rc_count Q e o h ∧ B k h ∧ solvesAt d R m S k h V
    let selects := fun t
        (choose : X → (X → X → Prop) → ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ n d, rpow_at Q e o t n d → rule d (choose n)
    let rates := fun t =>
      ∀ n, rc_count Q e o n → ∃ d p m, rpow_at Q e o t n d ∧
        rc_count Q e o p ∧ IntrinsicSum Q p e d ∧ IntrinsicSum Q d d m ∧
        ∀ R, SameViews Q R → prices n d p m R
    let accommodates := fun t (B C : X → X → X → Prop) =>
      ∀ n d, rpow_at Q e o t n d → ∀ R, SameViews Q R →
      ∀ a m, rpow_at Q e o t a m → ∀ S, SameViews Q S → ∀ V, legal d R m S V →
        checkIn d R m S V (B n) → solveIn d R m S V (C n)
    let oneBudget := fun (_ : X) k h => SameRow Q k e ∧ SameRow Q h e
    let enough := fun t (B : X → X → X → Prop) =>
      ∀ n d, rpow_at Q e o t n d → room (B n) d d
    let combinedBudget := fun (B C : X → X → X → Prop) (n k h : X) =>
      ∃ i j a b, rc_count Q e o i ∧ rc_count Q e o j ∧ rc_count Q e o a ∧ rc_count Q e o b ∧
        B n i j ∧ C n a b ∧ IntrinsicSum Q i a k ∧ IntrinsicSum Q j b h
    ∀ t, IntrinsicSum Q e e t → rates t → ∀ choose, selects t choose →
      ∀ B C, accommodates t oneBudget B → accommodates t B C →
        enough t (combinedBudget C C) := by
  intro equal move stage level stable binary sameOn admissibleAnswers legal finds
  intro derives query target forbid avoids exclusions rule blank named enlarge
  intro mix probe routes fresh flexible cells supplied offers pathAt serves
  intro solvesAt reads checksGiven retains completeAt prices room checkIn solveIn selects
  intro rates accommodates oneBudget enough combinedBudget
  intro t two each choose select B C first next
  obtain ⟨_,need,unit⟩ := branch_rate_first w ee back face sq miss turn t two each choose select B first
  obtain ⟨lift,up⟩ := branch_orientation w ee face turn
  have ht := an_sum_axis w am_unit am_unit two
  intro n d power
  have hn := rpow_count power
  rcases rc_cases hn with zero|⟨j,hj,step⟩
  · obtain ⟨b,p,m,pb,hp,bp,_,levels⟩ := each n hn
    have de := rpow_congr w power (rpow_zero ht) am_refl zero
    have be := rpow_congr w pb (rpow_zero ht) am_refl zero
    obtain ⟨z,_,count,_⟩ := rpow_total w ht (rc_succ hp bp)
    obtain ⟨V,ok,tests,lower⟩ := branch_rate_pattern w ee back face sq miss
      t n b p m z two pb hp bp count Q (views_self Q) (levels Q (views_self Q))
    obtain ⟨k,h,hk,hh,allow,x,y⟩ := unit n hn
    have roomB : room (B n) b e :=
      ⟨k,h,hk,hh,allow,fun lt => x (ro_lt_rows w lt am_refl be),y⟩
    have sol := next n b pb Q (views_self Q) b z count Q (views_self Q) V ok
      ((branch_rate_pad w b Q z Q V b e (B n)).1 roomB tests)
    obtain ⟨l,q,hl,hq,yes,large,wide⟩ := (branch_rate_pad w b Q z Q V b b (C n)).2.2 lower sol
    obtain ⟨u,lu⟩ := (an_group w).reversible.toProbeSum.total l l
    obtain ⟨v,qv⟩ := (an_group w).reversible.toProbeSum.total q q
    have db := am_trans de (am_rev be)
    have bigger (i a : X) (hi : rc_count Q e o i) (ia : IntrinsicSum Q i i a)
        (le : ¬ ro_less Q e o i b) : ¬ ro_less Q e o a d := by
      intro lt
      have low := ro_lt_rows w lt am_refl de
      have ae := branch_first w (branch_add w hi hi ia) low
      rcases rc_cases hi with zeroI|⟨s,hs,si⟩
      · exact le (ro_lt_rows w lt (am_trans ae (am_rev zeroI)) db)
      have live := roc_live w hs si
      have lowerI := (roc_gap w (rc_null am_refl) hi).mpr
        ⟨i,hi,live,((an_group w).reversible.toProbeSum.zero (ra_origin w) i).1⟩
      exact branch_lower w hi hi ia (ro_lt_rows w lowerI (am_rev ae) am_refl)
    exact ⟨u,v,branch_add w hl hl lu,branch_add w hq hq qv,
      ⟨l,q,l,q,hl,hq,hl,hq,yes,yes,lu,qv⟩,bigger l u hl lu large,bigger q v hq qv wide⟩
  obtain ⟨b,p,m,pb,hp,bp,_,old⟩ := each j hj
  have hb := rc_succ hp bp
  obtain ⟨c,prod,_⟩ := am_total w ht b
  have cd := rpow_congr w (rpow_succ pb step prod) power am_refl am_refl
  have twice := (ag_rows w am_refl am_refl cd).mp
    (ad_right w (an_group w) two am_one_left am_one_left prod)
  have live := (branch_positive_power w (ro_rise w (ro_unit w).1 (ro_unit w) two) pb).2
  have bd := (roc_gap w hb (branch_power_cancel w two power).1).mpr ⟨b,hb,live,twice⟩
  obtain ⟨u,q,l,pu,hq,qu,uu,levels⟩ := each n hn
  have du := rpow_congr w power pu am_refl am_refl
  obtain ⟨k,h,hk,hh,allowed,x,y⟩ := need n u q l pu hq qu uu (levels Q (views_self Q))
  have roomB : room (B n) b e := by
    refine ⟨k,h,hk,hh,allowed,?_,?_⟩
    · intro lt
      rcases branch_cut_successor w hq qu hb (ro_lt_rows w bd am_refl du) with smaller|same
      · exact x (ro_trans w lt smaller)
      exact x (ro_lt_rows w lt am_refl same)
    intro lt
    have no := branch_first w hh lt
    exact y (ro_lt_rows w ((roc_gap w (rc_null am_refl) hn).mpr
      ⟨n,hn,roc_live w hj step,((an_group w).reversible.toProbeSum.zero (ra_origin w) n).1⟩)
      (am_rev no) am_refl)
  obtain ⟨z,_,count,_⟩ := rpow_total w ht hb
  obtain ⟨V,archiveTask⟩ := branch_rate_pattern w ee back face sq miss
    t j b p m z two pb hp bp count Q (views_self Q) (old Q (views_self Q))
  obtain ⟨W,ok,checks,lower⟩ := branch_rate_section w ee back face sq miss
    lift up b d hb twice z V archiveTask
  have sol := next n d power Q (views_self Q) b z count Q (views_self Q) W ok
    ((branch_rate_pad w d Q z Q W b e (B n)).1 roomB checks)
  exact branch_rate_sum w C n b d hb twice
    ((branch_rate_pad w d Q z Q W b b (C n)).2.2 lower sol)

#print axioms branch_rate_next
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
