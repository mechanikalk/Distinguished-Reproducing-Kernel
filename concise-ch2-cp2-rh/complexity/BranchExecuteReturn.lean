import BranchExecuteExact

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

/-- Every first reading at a recovered level has an actual path.
    Its least additional depth is attained by one supplement, even
    through the paired return. Reading both together also suffices at
    the sum of their depths plus a single parent preparation. -/
theorem branch_execute_return (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let indexed := fun d (F : (X → X → Prop) → Prop) =>
      ∃ I : X → (X → X → Prop) → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
        (∀ U, F U ↔ ∃ i, I i U) ∧
        ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
    let hitsWithin := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) b =>
      ∃ T : (X → X → Prop) → Prop, (∀ A, T A → level m S A) ∧
        (∀ F, binary d R F → finds m S (V F) → ∃ A, T A ∧ V F A) ∧
        ∃ k, rc_count Q e o k ∧ ¬ ro_less Q e o b k ∧ indexed k T
    let fits := fun d R b (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → level b Q (W F)
    let visible := fun d R (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → equal (W F) (W G)
    let common := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) (Y : (((X → X → Prop) → Prop) → X → X → Prop)) F A =>
      ∀ G, binary d R G → equal (Y F) (Y G) → finds m S (V G) → V G A
    let shared := fun d R m S V Y =>
      ∀ F, binary d R F → ∃ A, level m S A ∧ common d R m S V Y F A
    let via := fun d R m S V b =>
      ∃ Y, fits d R b Y ∧ visible d R Y ∧ shared d R m S V Y
    let together := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)))
        (Y Z : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F, binary d R F → ∃ U, level m S U ∧ ∀ G, binary d R G →
        equal (Y F) (Y G) → equal (Z F) (Z G) → finds m S (V G) → V G U
    let after := fun d R m S V Y c =>
      ∃ Z, fits d R c Z ∧ visible d R Z ∧ together d R m S V Y Z
    let joint := fun d R m S V b c =>
      ∃ Y, fits d R b Y ∧ visible d R Y ∧ after d R m S V Y c
    let restricted := fun (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)))
        (Y : (((X → X → Prop) → Prop) → X → X → Prop)) A F U =>
      equal A (Y F) ∧ V F U
    let perValue := fun d R m S V b Y c =>
      ∀ A, level b Q A → hitsWithin d R m S (restricted V Y A) c
    let derives := fun d R (Y Z : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) → equal (Z F) (Z G)
    let serial := fun d R m S V b c =>
      ∃ Y Z, fits d R b Y ∧ visible d R Y ∧ fits d R c Z ∧
        derives d R Y Z ∧ shared d R m S V Z
    let minimum := fun d R m S V l => rc_count Q e o l ∧
      ∀ b, rc_count Q e o b → (hitsWithin d R m S V b ↔ ¬ ro_less Q e o b l)
    let depth := fun t l r => rc_count Q e o r ∧
      ∀ i b, rpow_at Q e o t i b → (¬ ro_less Q e o b l ↔ ¬ ro_less Q e o i r)
    let interfaces := fun t d R m S V r =>
      (∀ i b, rpow_at Q e o t i b →
        (via d R m S V b ↔ ¬ ro_less Q e o i r)) ∧
      ∀ i b j c, rpow_at Q e o t i b → rpow_at Q e o t j c →
        (serial d R m S V b c ↔ ¬ ro_less Q e o i r ∧ ¬ ro_less Q e o j r) ∧
        (∀ Y, fits d R b Y → visible d R Y →
          (after d R m S V Y c ↔ perValue d R m S V b Y c)) ∧
        ∀ h, IntrinsicSum Q i j h →
          (joint d R m S V b c ↔ ¬ ro_less Q e o h r) ∧
          (¬ ro_less Q e o h r ↔
            ∃ Y, fits d R b Y ∧ visible d R Y ∧ perValue d R m S V b Y c)
    let measured := fun t d R m S V l r =>
      minimum d R m S V l ∧ depth t l r ∧ interfaces t d R m S V r ∧
      (∀ k, minimum d R m S V k → SameRow Q l k) ∧
      ∀ h, depth t l h → SameRow Q r h
    let opposite := fun x y => ∃ a b c g,
      ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
      IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
    let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
    let paired := fun U => ReadThrough Q U (cross U)
    let across := fun (W : ((X → X → Prop) → Prop) → X → X → Prop) F => paired (W F)
    let loss := fun t d R m S V Y j =>
      ∀ k u, rpow_at Q e o t k u →
        (after d R m S V Y u ↔ ¬ ro_less Q e o k j)
    let remaining := fun t d R m S V Y j =>
      rc_count Q e o j ∧ loss t d R m S V Y j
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
    let coherent := fun get : (X → X → Prop) → X → X → Prop =>
      ∀ A B, equal A B → equal (get A) (get B)
    let agrees := fun d R (Y W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F, binary d R F → equal (Y F) (W F)
    let respects := fun (H : (X → X → Prop) → (X → X → Prop) → X → X → Prop) =>
      ∀ A B U V, equal A B → equal U V → equal (H A U) (H B V)
    let follows := fun d R m S V Y k h =>
      ∃ W, pathAt d R k h W ∧ together d R m S V Y W
    let combined := fun d R m S V Y W p s =>
      ∃ l U get, IntrinsicSum Q s p l ∧ pathAt d R l s U ∧
        derives d R U Y ∧ derives d R U W ∧ coherent get ∧
        serves d R m S V (fun F => get (U F)) ∧ pathAt d R l s (fun F => get (U F))
    let built := fun d R m S V Y k h c v p s =>
      ∃ W Z H, pathAt d R k h W ∧ fits d R c W ∧ visible d R W ∧
        together d R m S V Y W ∧ pathAt d R k h Z ∧ fits d R v Z ∧
        pathAt d R k h (across Z) ∧ agrees d R (fun F => cross (across Z F)) W ∧
        respects H ∧ serves d R m S V (fun F => H (Y F) (W F)) ∧
        serves d R m S V (fun F => H (Y F) (cross (across Z F))) ∧
        (∀ l q T, pathAt d R l q T → agrees d R T Y → ∀ x y,
          IntrinsicSum Q l k x → IntrinsicSum Q q h y → solvesAt d R m S x y V) ∧
        combined d R m S V Y W p s
    let directAnswer := fun d R m S V (Y W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∃ H, respects H ∧ serves d R m S V (fun F => H (Y F) (W F)) ∧
        ∀ k h, pathAt d R k h W → ∀ l q T, pathAt d R l q T → agrees d R T Y →
          ∀ x y, IntrinsicSum Q l k x → IntrinsicSum Q q h y →
            pathAt d R x y (fun F => H (T F) (W F)) ∧
            serves d R m S V (fun F => H (T F) (W F))
    let comparison := fun d R m S V Y j b k h c v p s =>
      ((∃ l, follows d R m S V Y l h) ↔ ¬ ro_less Q e o h j) ∧
      (follows d R m S V Y k h ↔ ¬ ro_less Q e o h j) ∧
      (built d R m S V Y k h c v p s ↔ ¬ ro_less Q e o h j) ∧
      ((∀ A, level b Q A → solvesAt d R m S k h (restricted V Y A)) ↔ ¬ ro_less Q e o h j)
    ∃ t, IntrinsicSum Q e e t ∧ ∀ n, rc_count Q e o n →
      ∃ d p z, rpow_at Q e o t n d ∧ rc_count Q e o p ∧ IntrinsicSum Q p e d ∧
        rpow_at Q e o t d z ∧ ∀ R, SameViews Q R →
          ∀ a, rc_count Q e o a → ∃ m, rpow_at Q e o t a m ∧ ∀ S, SameViews Q S →
            (∃ U, level m S U) ∧ ∀ V, legal d R m S V → ∃ l r,
              measured t d R m S V l r ∧ remaining t d R m S V (fun _ => Q) r ∧
              ∀ i, rc_count Q e o i → ∃ b, rpow_at Q e o t i b ∧
                ∀ Y, fits d R b Y → visible d R Y →
                  (∃ q T, IntrinsicSum Q i p q ∧ pathAt d R q i T ∧ agrees d R T Y) ∧
                  (∀ h c W, rpow_at Q e o t h c → fits d R c W → visible d R W →
                    (together d R m S V Y W ↔ directAnswer d R m S V Y W)) ∧
                  ∃ j, remaining t d R m S V Y j ∧ ¬ ro_less Q e o r j ∧
                    (∀ h, rc_count Q e o h → ∃ k c v s, rpow_at Q e o t h c ∧
                      IntrinsicSum Q h p k ∧ IntrinsicSum Q c c v ∧ IntrinsicSum Q i h s ∧
                      comparison d R m S V Y j b k h c v p s) ∧
                    ∃ k c v s x, rpow_at Q e o t j c ∧ IntrinsicSum Q j p k ∧
                      IntrinsicSum Q c c v ∧ IntrinsicSum Q i j s ∧ IntrinsicSum Q s p x ∧
                      built d R m S V Y k j c v p s ∧ ¬ ro_less Q e o s r ∧
                      solvesAt d R m S x s V := by
  intro equal move stage level stable binary sameOn admissibleAnswers legal finds
  intro indexed hitsWithin fits visible common shared via together after joint
  intro restricted perValue derives serial minimum depth interfaces measured opposite cross
  intro paired across loss remaining blank named enlarge mix probe routes
  intro fresh flexible cells supplied offers pathAt serves solvesAt coherent agrees
  intro respects follows combined built directAnswer comparison
  obtain ⟨t,two,each⟩ := branch_residual_return w ee back face sq miss turn
  obtain ⟨lift,up⟩ := branch_orientation w ee face turn
  have ht := an_sum_axis w am_unit am_unit two
  refine ⟨t,two,?_⟩
  intro n hn
  obtain ⟨d,z,power,count,_,atInput⟩ := each n hn
  rcases rc_cases (branch_power_cancel w two power).1 with gone|⟨p,hp,pd⟩
  · exact ((branch_positive_power w (ro_rise w (ro_unit w).1 (ro_unit w) two) power).2 gone).elim
  refine ⟨d,p,z,power,hp,pd,count,?_⟩
  intro R base a ha
  obtain ⟨m,pa,atLevel⟩ := (atInput R base).2 a ha
  refine ⟨m,pa,?_⟩
  intro S live
  obtain ⟨someA,all⟩ := atLevel S live
  refine ⟨someA,?_⟩
  intro V ok
  obtain ⟨l,r,measure,first,later,_⟩ := all V ok
  have iface := measure.2.2.1
  refine ⟨l,r,measure,first.1,?_⟩
  intro i hi
  obtain ⟨b,_,pi,_⟩ := rpow_total w ht hi
  refine ⟨b,pi,?_⟩
  intro Y y seen
  obtain ⟨j,report,bound⟩ := later Y ⟨i,b,pi,y,seen⟩
  have need := report.1
  have atDepth : ∀ h, rc_count Q e o h → ∃ k c v s, rpow_at Q e o t h c ∧
      IntrinsicSum Q h p k ∧ IntrinsicSum Q c c v ∧ IntrinsicSum Q i h s ∧
      comparison d R m S V Y j b k h c v p s := by
    intro h hh
    obtain ⟨c,_,size,_⟩ := rpow_total w ht hh
    obtain ⟨k,total⟩ := (an_group w).reversible.toProbeSum.total h p
    obtain ⟨v,twice⟩ := (an_group w).reversible.toProbeSum.total c c
    obtain ⟨s,sum⟩ := (an_group w).reversible.toProbeSum.total i h
    exact ⟨k,c,v,s,size,total,twice,sum,branch_execute_exact w ee back face sq miss turn
      lift up t n d p z two power hp pd count R base a m pa S live someA V ok r iface
      i b Y j pi y seen need k h c v s size total twice sum⟩
  refine ⟨branch_execute_level w ee back face sq miss turn lift up t n d p z two power
    hp pd count R base i b pi Y y seen,
    branch_execute_direct w ee back face sq miss turn t n d z two power count R base
      a m pa S live V ok i b Y pi y seen,j,need,bound,atDepth,?_⟩
  obtain ⟨k,c,v,s,size,total,twice,sum,law⟩ := atDepth j need.1
  have yes : ¬ ro_less Q e o j j := fun lt => ro_strict w lt am_refl
  have existsPath := law.2.2.1.mpr yes
  have lower := ((iface.2 i b j c pi size).2.2 s sum).1.mp
    ⟨Y,y,seen,(need.2 j c size).mpr yes⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,x,U,get,add,_,_,_,_,answer,run⟩ := existsPath
  exact ⟨k,c,v,s,x,size,total,twice,sum,add,law.2.2.1.mpr yes,lower,_,run,answer⟩

#print axioms branch_execute_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
