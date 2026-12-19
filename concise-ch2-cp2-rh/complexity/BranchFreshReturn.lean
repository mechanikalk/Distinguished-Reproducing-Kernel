import BranchFreshStop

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

/-- At every step allow extra supplied tables with individually
    determined entries. The protected constructions still attain
    both minima against this enlarged collection of paths. -/
theorem branch_fresh_return (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let fits := fun d R b (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → level b Q (W F)
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let opposite := fun x y => ∃ a b c g,
      ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
      IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
    let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
    let paired := fun U => ReadThrough Q U (cross U)
    let across := fun (W : ((X → X → Prop) → Prop) → X → X → Prop) F => paired (W F)
    let protects := fun d R b (W Z : ((X → X → Prop) → Prop) → X → X → Prop) =>
      fits d R b Z ∧ (∀ F, binary d R F → root (W F) (Z F) ∧ equal (cross (across Z F)) (W F)) ∧
        ∀ F G, binary d R F → binary d R G →
          (equal (across Z F) (across Z G) ↔ equal (W F) (W G))
    let tracks := fun d R (H : (X → X → Prop) → Prop) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G →
        (equal (W F) (W G) ↔ ∀ U, level d R U → H U → (F U ↔ G U))
    let stored := fun d R b H V => binary d R H ∧ fits d R b V ∧ tracks d R H V
    let recorded := fun d R b V => ∃ H, stored d R b H V
    let transmitted := fun (lift : ((X → X → Prop) → X → X → Prop)) (V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      across (fun F => lift (V F))
    let clean := fun d R b c (lift : ((X → X → Prop) → X → X → Prop)) (V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      recorded d R b V ∧ protects d R c V (fun F => lift (V F))
    let derives := fun d R (Y Z : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) → equal (Z F) (Z G)
    let put := fun d R (L : (((X → X → Prop) → Prop) → X → X → Prop) → Prop) V W =>
      L W ∨ derives d R V W
    let combines := fun d R (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G →
        equal (Y F) (Y G) → equal (Z F) (Z G) → equal (V F) (V G)
    let reads := fun d R (M : (((X → X → Prop) → Prop) → X → X → Prop)) (B : ((X → X → Prop) → Prop) → Prop) =>
      (∀ F, binary d R F → B F ∨ ¬ B F) ∧
      ∀ F G, binary d R F → binary d R G → equal (M F) (M G) → (B F ↔ B G)
    let transit := fun d R b c lift k h L W =>
      ∀ P : X → X → ((((X → X → Prop) → Prop) → X → X → Prop) → Prop) → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i a S T, rc_count Q e o i → rc_count Q e o a → P i a S (fun _ => T)) →
        (∀ i j a (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) Y Z V U,
          rc_count Q e o i → IntrinsicSum Q i e j →
          S Y → S Z → clean d R b c lift Y → clean d R b c lift Z → clean d R b c lift V →
          combines d R (transmitted lift Y) (transmitted lift Z) V →
          P i a (put d R S V) U → P j a S U) →
        (∀ i j a x (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) M B Y Z V,
          rc_count Q e o i → IntrinsicSum Q i e j →
          rc_count Q e o a → IntrinsicSum Q a e x →
          S M → clean d R b c lift M → reads d R (transmitted lift M) B →
          P i a S Y → P i a S Z →
          (∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))) →
          P j x S V) → P k h L W
    let fixedAt := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) A =>
      ∀ F G, binary d R F → binary d R G → (F A ↔ G A) → equal (W F) (W G)
    let initial := fun d R W => ∃ A, level d R A ∧ fixedAt d R W A
    let orients := fun (lift : ((X → X → Prop) → X → X → Prop)) =>
      (∀ A, SameViews Q A → root A (lift A)) ∧
      ∀ A B, SameViews Q A → SameViews Q B → (equal (lift A) (lift B) ↔ equal A B)
    let enlarge := fun (C : (((X → X → Prop) → Prop) → Prop)) (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) (V W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      S W ∨ ∀ F G, C F → C G → equal (V F) (V G) → equal (W F) (W G)
    let mix := fun (C : (((X → X → Prop) → Prop) → Prop)) (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, C F → C G → equal (Y F) (Y G) → equal (Z F) (Z G) → equal (V F) (V G)
    let probe := fun (C : (((X → X → Prop) → Prop) → Prop)) (M : (((X → X → Prop) → Prop) → X → X → Prop)) (B : (((X → X → Prop) → Prop) → Prop)) =>
      (∀ F, C F → B F ∨ ¬ B F) ∧
      ∀ F G, C F → C G → equal (M F) (M G) → (B F ↔ B G)
    let routes := fun (C B : (((X → X → Prop) → Prop) → Prop)) (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F, C F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))
    let direct := fun d R k W =>
      ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i T, rc_count Q e o i → P i (fun _ => T)) →
        (∀ i j A Y Z V, rc_count Q e o i → IntrinsicSum Q i e j →
          level d R A → P i Y → P i Z →
          (∀ F, binary d R F → (F A → equal (V F) (Y F)) ∧ (¬ F A → equal (V F) (Z F))) →
          P j V) → P k W
    let cells := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → ∀ i j, ∃ A, level d R A ∧
        ∀ G, binary d R G → (F A ↔ G A) → (W F i j ↔ W G i j)
    let viaPair := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
      ∃ W, cells d R W ∧ ∀ F, binary d R F →
        SameViews Q (W F) ∧ (cross (paired (W F)) e e ↔ B F)
    let returnsViaPair := fun d R h W =>
      ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ j T, rc_count Q e o j → P j (fun _ => T)) →
        (∀ i j (B : ((X → X → Prop) → Prop) → Prop) Y Z V,
          rc_count Q e o i → IntrinsicSum Q i e j →
          (∀ F, binary d R F → B F ∨ ¬ B F) → viaPair d R B → P i Y → P i Z →
          (∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))) →
          P j V) → P h W
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let off := fun _ : X → X → Prop => ¬ Q e e
    let separates := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → equal (W off) (W F) → ¬ finds d R F
    let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
    let target := fun S i j u v =>
      ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
    let forbid := fun d R (F : (X → X → Prop) → Prop) j =>
      level d R (target Q e j) ∧ ¬ F (target Q e j)
    let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
    let checksAll := fun d m R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∃ check : (X → X → Prop) → (X → X → Prop) → Prop,
        ∀ F, binary d R F → ∀ T, equal (W F) T → ∀ U, level m R U →
          (check T U ↔ avoids (forbid d R F) U)
    let produces := fun d m R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∃ get : (X → X → Prop) → X → X → Prop,
        ∀ F, binary d R F → ∀ T, equal (W F) T →
          level m R (get T) ∧
          (finds m R (avoids (forbid d R F)) → avoids (forbid d R F) (get T))
    let answers := fun d R W B =>
      reads d R W B ∧ ∀ F, binary d R F →
        SameViews Q (W F) ∧ (cross (paired (W F)) e e ↔ B F)
    let accepts := fun d m R F => finds m R (avoids (forbid d R F))
    let detects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → (equal (W off) (W F) ↔ ¬ finds d R F)
    let marks := fun t i A => SameViews Q A ∧ ∃ a, move A e a ∧ rpow_at Q e o t i a
    let choose := fun (p : Prop) (U V : X → X → Prop) i j => (p ∧ U i j) ∨ (¬ p ∧ V i j)
    let walk := fun t n d R M Y H =>
      ∀ P : X → X → (X → X → Prop) →
          (((X → X → Prop) → Prop) → X → X → Prop) →
          (((X → X → Prop) → Prop) → X → X → Prop) →
          (((X → X → Prop) → Prop) → (X → X → Prop) → Prop) → Prop,
        (∀ j k A D, SameRow Q j o → SameRow Q k e → SameViews Q A → marks t e D →
          P j k A (fun F => choose (F A) D Q) (fun _ => A) (fun _ _ => ¬ Q e e)) →
        (∀ i j k l A S T B C V W J L,
          rc_count Q e o i → IntrinsicSum Q i e j → rc_count Q e o k → IntrinsicSum Q k k l →
          SameViews Q A → root A S → root A T → ¬ equal S T →
          P i k S B V J → P i k T C W L →
          P j l A (fun F => ReadThrough Q (B F) (C F))
            (fun F => choose (query Q e e (B F)) (W F) (V F))
            (fun F U => level k S U ∨
              (query Q e e (B F) ∧ L F U) ∨ (¬ query Q e e (B F) ∧ J F U))) →
        P n d R M Y H
    let tags := fun (name : (X → X → Prop) → Prop → X → X → Prop) =>
      (∀ A, SameViews Q A → ∀ p : Prop, (p ∨ ¬ p) → root A (name A p)) ∧
      ∀ A B, SameViews Q A → SameViews Q B → ∀ p q : Prop, (p ∨ ¬ p) → (q ∨ ¬ q) →
        (equal (name A p) (name B q) ↔ equal A B ∧ (p ↔ q))
    let report := fun (name : (X → X → Prop) → Prop → X → X → Prop)
        (Y : ((X → X → Prop) → Prop) → X → X → Prop) F => name (Y F) (F (Y F))
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let supplied := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → named (W F)
    let offers := fun d R W => ∃ V, supplied d R V ∧ cells d R V ∧ derives d R V W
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
    ∃ lift t name, orients lift ∧ IntrinsicSum Q e e t ∧ tags name ∧ rc_count Q e o o ∧
      ∀ n, rc_count Q e o n → ∃ d p m j b c,
        rpow_at Q e o t n d ∧ rc_count Q e o p ∧ IntrinsicSum Q p e d ∧
        IntrinsicSum Q d d m ∧ IntrinsicSum Q n e j ∧ level d Q Q ∧
        rpow_at Q e o t d b ∧ IntrinsicSum Q b b c ∧
        ∀ R, SameViews Q R →
          (∀ k h W, transit d R b c lift k h (initial d R) W →
            flexible k h (binary d R) (offers d R) W) ∧
          (∀ k W, ((∃ h, flexible k h (binary d R) (offers d R) W) ↔ direct d R k W) ∧
            (direct d R k W ↔ returnsViaPair d R k W)) ∧
          (∀ U, level m R U →
            (∃ W, transit d R b c lift e e (initial d R) W ∧
              answers d R W (fun F => avoids (forbid d R F) U)) ∧
            ∀ k h W, flexible k h (binary d R) (offers d R) W →
              reads d R W (fun F => avoids (forbid d R F) U) →
              ¬ ro_less Q e o k e ∧ ¬ ro_less Q e o h e) ∧
          (∀ k h W, flexible k h (binary d R) (offers d R) W →
            (separates d R W → ¬ ro_less Q e o k d) ∧
            (produces d m R W → ¬ ro_less Q e o k p ∧ ¬ ro_less Q e o h n ∧
              (separates d R W → ro_less Q e o n h)) ∧
            (checksAll d m R W → ¬ ro_less Q e o h d)) ∧
          ((∃ W, transit d R b c lift d e (initial d R) W ∧ answers d R W (accepts d m R)) ∧
          ∀ k h W, flexible k h (binary d R) (offers d R) W → reads d R W (accepts d m R) →
            ¬ ro_less Q e o k d ∧ ¬ ro_less Q e o h e) ∧
          ((∃ W, transit d R b c lift d d (initial d R) W ∧ checksAll d m R W ∧ produces d m R W) ∧
          ∀ k h W, flexible k h (binary d R) (offers d R) W → checksAll d m R W →
            ¬ ro_less Q e o k d ∧ ¬ ro_less Q e o h d) ∧
          ∃ M Y H, walk t n d R M Y H ∧
            transit d R b c lift p n (initial d R) Y ∧ produces d m R Y ∧ ¬ separates d R Y ∧
            transit d R b c lift d j (initial d R) (report name Y) ∧
            produces d m R (report name Y) ∧ detects d R (report name Y) ∧
            separates d R (report name Y) ∧
            ∀ F, binary d R F → level m R (report name Y F) ∧
              equal (cross (paired (report name Y F))) (Y F) ∧
              (avoids (forbid d R F) (report name Y F) ↔ accepts d m R F) := by
  intro equal move stage level stable binary fits root opposite cross paired across protects
  intro tracks stored recorded transmitted clean derives put combines reads transit fixedAt
  intro initial orients enlarge mix probe routes direct cells viaPair returnsViaPair
  intro finds off separates query target forbid avoids checksAll produces answers accepts detects
  intro marks choose walk tags report blank named supplied offers fresh flexible
  let adaptive := fun k h C L W =>
    ∀ P : X → X → (((X → X → Prop) → Prop) → Prop) → ((((X → X → Prop) → Prop) → X → X → Prop) → Prop) → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
      (∀ i a D S T, rc_count Q e o i → rc_count Q e o a → P i a D S (fun _ => T)) →
      (∀ i j a D (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) Y Z V U,
        rc_count Q e o i → IntrinsicSum Q i e j →
        S Y → S Z → mix D Y Z V → P i a D (enlarge D S V) U → P j a D S U) →
      (∀ i j a b (D : (((X → X → Prop) → Prop) → Prop)) (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) M B Y Z V,
        rc_count Q e o i → IntrinsicSum Q i e j →
        rc_count Q e o a → IntrinsicSum Q a e b →
        S M → probe D M B →
        P i a (fun F => D F ∧ B F) S Y → P i a (fun F => D F ∧ ¬ B F) S Z →
        routes D B Y Z V → P j b D S V) → P k h C L W
  obtain ⟨lift,t,name,up,two,tag,zero,each⟩ := branch_local_return w ee back face sq miss turn
  refine ⟨lift,t,name,up,two,tag,zero,?_⟩
  intro n hn
  obtain ⟨d,p,m,j,b,c,power,hp,pd,dd,next,live,count,bb,all⟩ := each n hn
  refine ⟨d,p,m,j,b,c,power,hp,pd,dd,next,live,count,bb,?_⟩
  intro R r
  obtain ⟨prior,_,check,lower,⟨answer,price⟩,⟨keep,bound⟩,walked⟩ := all R r
  have stock := branch_fresh_stock w ee back face sq miss d R
  obtain ⟨pick,rule⟩ := branch_uniform_choice w ee back face sq miss turn t n d two power
  have a := (rule R off r ⟨fun _ _ _ => Iff.rfl,fun _ _ => .inr (fun no => no ee)⟩).1
  have cmp := branch_fresh_total w ee back face sq miss d R _ a
  have steps (k h : X) (W : (((X → X → Prop) → Prop) → X → X → Prop))
      (path : flexible k h (binary d R) (offers d R) W) :
      ∃ z, adaptive k z (binary d R) (initial d R) W := by
    obtain ⟨z,run⟩ := (cmp k W).2.2.mp ⟨h,path⟩
    exact ⟨z,branch_local_relax Q e o d R k z _ W run⟩
  have questions (k h : X) (W : (((X → X → Prop) → Prop) → X → X → Prop))
      (path : flexible k h (binary d R) (offers d R) W) :
      (produces d m R W → ¬ ro_less Q e o h n ∧ (separates d R W → ro_less Q e o n h)) ∧
      (checksAll d m R W → ¬ ro_less Q e o h d) := by
    obtain ⟨V,ask,same⟩ := branch_fresh_history Q e o ee d R k h _ _ W path (fun _ f => .inl f)
    exact branch_fresh_depth w ee back face sq miss turn t n d m two power dd R r h W
      ⟨V,ask,fun F f => same F f f⟩
  refine ⟨fun k h W path => branch_fresh_include Q e o k h _ _ W
      ((prior k h W).1.mpr path) _ (fun M => (stock M).mpr),
    fun k W => ⟨(cmp k W).1,(cmp k W).2.1⟩,?_,?_,⟨answer,?_⟩,⟨keep,?_⟩,walked⟩
  · intro U u
    obtain ⟨made,need⟩ := check U u
    refine ⟨made,?_⟩
    intro k h W path read
    obtain ⟨z,run⟩ := steps k h W path
    exact ⟨(need k z W run read).1,fun lt =>
      (need o h W (branch_fresh_stop w k h _ _ W path lt _) read).2 lt⟩
  · intro k h W path
    obtain ⟨z,run⟩ := steps k h W path
    have old := lower k z W run
    have depth := questions k h W path
    exact ⟨old.1,fun out => ⟨(old.2.1 out).1,depth.1 out⟩,depth.2⟩
  · intro k h W path read
    obtain ⟨z,run⟩ := steps k h W path
    exact ⟨(price k z W run read).1,fun lt =>
      (price o h W (branch_fresh_stop w k h _ _ W path lt _) read).2 lt⟩
  intro k h W path ok
  obtain ⟨z,run⟩ := steps k h W path
  exact ⟨(bound k z W run ok).1,(questions k h W path).2 ok⟩

#print axioms branch_fresh_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
