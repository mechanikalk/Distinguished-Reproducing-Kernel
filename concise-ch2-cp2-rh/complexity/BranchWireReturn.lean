import BranchWireGap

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

/-- One orientation and the counts from the marked unit suffice at
    every depth. This supplies levels, witnesses, separating questions,
    exact carrier sizes and runs without an external comparison scale. -/
theorem branch_wire_return (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let fixedAt := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) A =>
      ∀ F G, binary d R F → binary d R G → (F A ↔ G A) → equal (W F) (W G)
    let initial := fun d R W => ∃ A, level d R A ∧ fixedAt d R W A
    let derives := fun d R (Y Z : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) → equal (Z F) (Z G)
    let put := fun d R (L : (((X → X → Prop) → Prop) → X → X → Prop) → Prop) V W =>
      L W ∨ derives d R V W
    let combines := fun d R (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G →
        equal (Y F) (Y G) → equal (Z F) (Z G) → equal (V F) (V G)
    let joins := fun d R k L W =>
      ∀ P : X → ((((X → X → Prop) → Prop) → X → X → Prop) → Prop) → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i (S : (((X → X → Prop) → Prop) → X → X → Prop) → Prop) V, SameRow Q i o → S V → P i S V) →
        (∀ i j (S : (((X → X → Prop) → Prop) → X → X → Prop) → Prop) Y Z V U,
          rc_count Q e o i → IntrinsicSum Q i e j →
          S Y → S Z → combines d R Y Z V → P i (put d R S V) U → P j S U) →
        P k L W
    let fits := fun d R b (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → level b Q (W F)
    let formed := fun d R p b W => ∃ Y, joins d R p (initial d R) Y ∧ fits d R b Y ∧ derives d R Y W
    let reads := fun d R (M : (((X → X → Prop) → Prop) → X → X → Prop)) (B : ((X → X → Prop) → Prop) → Prop) =>
      (∀ F, binary d R F → B F ∨ ¬ B F) ∧
      ∀ F G, binary d R F → binary d R G → equal (M F) (M G) → (B F ↔ B G)
    let readings := fun d R M h D =>
      ∀ P : X → (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop) → Prop) → Prop,
        (∀ i, SameRow Q i o → P i (fun _ _ => Q e e)) →
        (∀ i j C B, rc_count Q e o i → IntrinsicSum Q i e j → reads d R M B →
          P i C → P j (fun F G => C F G ∧ (B F ↔ B G))) → P h D
    let resolvesOn := fun d R (D : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop) → Prop)) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → D F G → equal (W F) (W G)
    let staged := fun d R p h W => ∃ M D, joins d R p (initial d R) M ∧
      readings d R M h D ∧ resolvesOn d R D W
    let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → (F U ↔ G U)
    let visible := fun d R (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → equal (W F) (W G)
    let agrees := fun d R (Y W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F, binary d R F → equal (Y F) (W F)
    let asks := fun d R h W =>
      ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ j T, SameRow Q j o → P j (fun _ => T)) →
        (∀ i j (B : ((X → X → Prop) → Prop) → Prop) Y Z V,
          rc_count Q e o i → IntrinsicSum Q i e j →
          (∀ F, binary d R F → B F ∨ ¬ B F) → P i Y → P i Z →
          (∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))) →
          P j V) → P h W
    let answered := fun d R h W => ∃ V, asks d R h V ∧ agrees d R V W
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let orients := fun (lift : ((X → X → Prop) → X → X → Prop)) =>
      (∀ A, SameViews Q A → root A (lift A)) ∧
      ∀ A B, SameViews Q A → SameViews Q B → (equal (lift A) (lift B) ↔ equal A B)
    let opposite := fun x y => ∃ a b c g,
      ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
      IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
    let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
    let paired := fun U => ReadThrough Q U (cross U)
    let across := fun (W : ((X → X → Prop) → Prop) → X → X → Prop) F => paired (W F)
    let passed := fun d R p c W => ∃ Z, joins d R p (initial d R) Z ∧ fits d R c Z ∧
      derives d R (across Z) W
    let cells := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → ∀ i j, ∃ A, level d R A ∧
        ∀ G, binary d R G → (F A ↔ G A) → (W F i j ↔ W G i j)
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let supplied := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → named (W F)
    let offers := fun d R W => ∃ V, supplied d R V ∧ cells d R V ∧ derives d R V W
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
    let attainable := fun d R h W => ∃ k V, flexible k h (binary d R) (offers d R) V ∧
      agrees d R V W
    let runs := fun d R k h L W =>
      ∀ P : X → X → ((((X → X → Prop) → Prop) → X → X → Prop) → Prop) → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i a S T, SameRow Q i o → SameRow Q a o → P i a S (fun _ => T)) →
        (∀ i j a (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) Y Z V U,
          rc_count Q e o i → IntrinsicSum Q i e j →
          S Y → S Z → combines d R Y Z V → P i a (put d R S V) U → P j a S U) →
        (∀ i j a b (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) M B Y Z V,
          rc_count Q e o i → IntrinsicSum Q i e j →
          rc_count Q e o a → IntrinsicSum Q a e b →
          S M → reads d R M B → P i a S Y → P i a S Z →
          (∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))) →
          P j b S V) → P k h L W
    let executed := fun d R p h W => ∃ k V, IntrinsicSum Q h p k ∧
      runs d R k h (initial d R) V ∧ agrees d R V W
    let expresses := fun d R b W => ∃ Y, fits d R b Y ∧ visible d R Y ∧ derives d R Y W
    let secured := fun d R c W => ∃ Z, fits d R c Z ∧ visible d R Z ∧ derives d R (across Z) W
    let indexed := fun d (F : (X → X → Prop) → Prop) =>
      ∃ I : X → (X → X → Prop) → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
        (∀ U, F U ↔ ∃ i, I i U) ∧
        ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
    let represented := fun (S : ((X → X → Prop) → Prop)) A => ∃ U, S U ∧ equal A U
    let carried := fun d R S (Y : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F, binary d R F → represented S (Y F)
    let decodes := fun d R (Y W : (((X → X → Prop) → Prop) → X → X → Prop)) (get : ((X → X → Prop) → X → X → Prop)) =>
      ∀ F, binary d R F → ∀ T, equal (Y F) T → equal (W F) (get T)
    let lastBit := fun (lift : ((X → X → Prop) → X → X → Prop)) (U : X → X → Prop) =>
      equal U (lift (ReadThrough Q U U))
    let square := fun U => ReadThrough Q U U
    let digits := fun lift h D =>
      ∀ P : X → ((X → X → Prop) → (X → X → Prop) → Prop) → Prop,
        (∀ i, SameRow Q i o → P i (fun _ _ => Q e e)) →
        (∀ i j C, rc_count Q e o i → IntrinsicSum Q i e j → P i C →
          P j (fun U V => C (square U) (square V) ∧ (lastBit lift U ↔ lastBit lift V))) → P h D
    let separatesOn := fun b (D : ((X → X → Prop) → (X → X → Prop) → Prop)) =>
      ∀ U V, level b Q U → level b Q V → (D U V ↔ equal U V)
    let crossesAt := fun d R b W => ∃ Z, fits d R b Z ∧ derives d R (across Z) W
    let fromList := fun d R h W => ∃ M D, readings d R M h D ∧ resolvesOn d R D W
    let sends := fun d R (S : ((X → X → Prop) → Prop)) W =>
      ∃ Y : (((X → X → Prop) → Prop) → X → X → Prop), (∀ F, binary d R F → represented S (Y F)) ∧
        derives d R Y W
    let fitsSize := fun d R k W => ∃ S, indexed k S ∧ sends d R S W
    let possibleOn := fun d R S (P : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) =>
      ∃ Y, carried d R S Y ∧ P Y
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
    let accepts := fun d m R F => finds m R (avoids (forbid d R F))
    ∃ lift t, orients lift ∧ IntrinsicSum Q e e t ∧ rc_count Q e o o ∧
      (∀ h, rc_count Q e o h → ∃ b n d m,
        rpow_at Q e o t h b ∧ IntrinsicSum Q h e n ∧ rpow_at Q e o t n d ∧
        IntrinsicSum Q d d m ∧ ro_less Q e o b d ∧
        ∀ R, SameViews Q R →
          (∃ U, level m R U) ∧
          possibleOn d R (level t Q) (fun W => reads d R W (accepts d m R)) ∧
          (∀ U, level m R U →
            possibleOn d R (level t Q) (fun W => reads d R W (fun F => avoids (forbid d R F) U))) ∧
          ¬ possibleOn d R (level b Q) (produces d m R) ∧
          (¬ ∃ W, answered d R h W ∧ produces d m R W) ∧
          ∃ W, attainable d R n W ∧ produces d m R W) ∧
      (∀ h, rc_count Q e o h → ∃ b c, rpow_at Q e o t h b ∧ IntrinsicSum Q b b c ∧
        level b Q Q ∧ indexed b (level b Q) ∧
        (∃ D, digits lift h D ∧ separatesOn b D ∧
            ∀ d R M Y, fits d R b Y → derives d R M Y →
              readings d R M h (fun F G => D (Y F) (Y G))) ∧
        ∀ d R W, (answered d R h W ↔ fitsSize d R b W) ∧
          (answered d R h W ↔ crossesAt d R c W) ∧
          (fromList d R h W ↔ answered d R h W)) ∧
      ∀ n, rc_count Q e o n → ∃ d p m j z, rpow_at Q e o t n d ∧
        rc_count Q e o p ∧ IntrinsicSum Q p e d ∧ IntrinsicSum Q d d m ∧
        IntrinsicSum Q d e j ∧ rpow_at Q e o t d z ∧ level d Q Q ∧
        ∀ R, SameViews Q R →
          (∃ U, level m R U) ∧
          (∀ k S, rc_count Q e o k → indexed k S →
              (possibleOn d R S (fun W => reads d R W (accepts d m R)) ↔ ¬ ro_less Q e o k t) ∧
              (∀ U, level m R U →
                (possibleOn d R S (fun W => reads d R W (fun F => avoids (forbid d R F) U)) ↔
                  ¬ ro_less Q e o k t)) ∧
              (possibleOn d R S (produces d m R) ↔ ¬ ro_less Q e o k d) ∧
              (possibleOn d R S (fun W => produces d m R W ∧ separates d R W) ↔
                ¬ ro_less Q e o k j) ∧
              (possibleOn d R S (checksAll d m R) ↔ ¬ ro_less Q e o k z)) ∧
          ∀ h, rc_count Q e o h → ∃ b c, rpow_at Q e o t h b ∧ IntrinsicSum Q b b c ∧
            (∀ W, (attainable d R h W ↔ visible d R W ∧ answered d R h W) ∧
                (attainable d R h W ↔ expresses d R b W) ∧
                (expresses d R b W ↔ secured d R c W) ∧
                (attainable d R h W ↔ staged d R p h W) ∧
                (staged d R p h W ↔ executed d R p h W) ∧
                (∀ i, rc_count Q e o i →
                  (staged d R i h W ↔ joins d R i (initial d R) W ∧ answered d R h W) ∧
                  (staged d R i h W ↔ formed d R i b W) ∧
                  (formed d R i b W ↔ passed d R i c W))) ∧
            ∀ W, ∀ k S, rc_count Q e o k → indexed k S → ¬ ro_less Q e o k b →
              (attainable d R h W ↔
                ∃ Y Z V get, fits d R b Y ∧ visible d R Y ∧ fits d R c Z ∧ visible d R Z ∧
                  carried d R S V ∧ executed d R p h V ∧ decodes d R V W get ∧
                  (∀ F, binary d R F → equal (Z F) (lift (Y F)) ∧
                    equal (cross (across Z F)) (Y F)) ∧
                  ∀ F G, binary d R F → binary d R G →
                    (equal (V F) (V G) ↔ equal (cross (across Z F)) (cross (across Z G)))) := by
  intro equal move stage level stable binary fixedAt initial derives put combines joins fits
  intro formed reads readings resolvesOn staged sameOn visible agrees asks answered root orients
  intro opposite cross paired across passed cells blank named supplied offers enlarge mix probe
  intro routes fresh flexible attainable runs executed expresses secured indexed represented
  intro carried decodes lastBit square digits separatesOn crossesAt fromList sends
  intro fitsSize possibleOn finds off separates query target forbid avoids checksAll produces
  intro accepts
  obtain ⟨lift,up⟩ := branch_orientation w ee face turn
  obtain ⟨t,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have ht := an_sum_axis w am_unit am_unit two
  refine ⟨lift,t,up,two,rc_null am_refl,branch_wire_gap w ee back face sq miss turn t two,?_,?_⟩
  · intro h hh
    obtain ⟨b,_,size,_⟩ := rpow_total w ht hh
    obtain ⟨c,bb⟩ := (an_group w).reversible.toProbeSum.total b b
    refine ⟨b,c,size,bb,branch_unit_return w b (branch_power_cancel w two size).1,
      branch_index_level w ee t h b two size Q (views_self Q),
      branch_wire_digits w ee back face sq miss lift up t h b two size,?_⟩
    intro d R W
    obtain ⟨one,pair,seq⟩ :=
      branch_wire_capacity w ee back face sq miss turn t h b c two size bb d R W
    exact ⟨one.trans (branch_wire_size w ee t h b two size d R W).1,one.trans pair,seq⟩
  intro n hn
  obtain ⟨d,_,power,_⟩ := rpow_total w ht hn
  have hd := (branch_power_cancel w two power).1
  rcases rc_cases hd with zero|⟨p,hp,pd⟩
  · exact ((branch_positive_power w (ro_rise w (ro_unit w).1 (ro_unit w) two) power).2 zero).elim
  obtain ⟨m,dd⟩ := (an_group w).reversible.toProbeSum.total d d
  obtain ⟨j,step⟩ := (an_group w).reversible.toProbeSum.total d e
  obtain ⟨z,_,count,_⟩ := rpow_total w ht hd
  refine ⟨d,p,m,j,z,power,hp,pd,dd,step,count,branch_unit_return w d hd,?_⟩
  intro R r
  obtain ⟨_,all,onto,_⟩ := branch_index_level w ee t n d two power R r
  obtain ⟨A,a⟩ := all p hp (roc_next w pd)
  have live := (onto A).mpr ⟨p,a⟩
  have rootA := up.1 _ (branch_last Q e o d R _ live)
  refine ⟨⟨_,(branch_root_level w d m hd dd R _ _ rootA).mpr live⟩,
    branch_wire_cost w ee back face sq miss turn t n d m j z two power dd step count R r,?_⟩
  intro h hh
  obtain ⟨b,_,size,_⟩ := rpow_total w ht hh
  obtain ⟨c,bb⟩ := (an_group w).reversible.toProbeSum.total b b
  exact ⟨b,c,size,bb,
    branch_wire_exact w ee back face sq miss turn lift up t n d p z two power hp pd count
      R r h b c size bb,
    branch_wire_relay w ee back face sq miss turn lift up t n d p z two power hp pd count
      R r h b c size bb⟩

#print axioms branch_wire_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
