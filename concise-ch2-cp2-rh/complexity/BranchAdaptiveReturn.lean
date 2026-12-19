import BranchLastRead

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

/-- The same walk realizes the minimum binary depth for witness
    recovery, and with one more answer for reporting success as well.
    Its requested products on the rejecting path use every parent
    other than the one returned. -/
theorem branch_adaptive_return (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → (F U ↔ G U)
    let off := fun _ : X → X → Prop => ¬ Q e e
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let marks := fun t i A => SameViews Q A ∧ ∃ a, move A e a ∧ rpow_at Q e o t i a
    let choose := fun (p : Prop) (U V : X → X → Prop) i j => (p ∧ U i j) ∨ (¬ p ∧ V i j)
    let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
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
    let chooses := fun d R (Y : ((X → X → Prop) → Prop) → X → X → Prop) =>
      (∀ F, binary d R F → level d R (Y F) ∧ (F (Y F) ↔ finds d R F)) ∧
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → equal (Y F) (Y G)
    let report := fun (name : (X → X → Prop) → Prop → X → X → Prop)
        (Y : ((X → X → Prop) → Prop) → X → X → Prop) F => name (Y F) (F (Y F))
    let covers := fun d R (Y : ((X → X → Prop) → Prop) → X → X → Prop)
        (H : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop) =>
      (∀ F U, H F U → level d R U) ∧
      (∀ F G, binary d R F → binary d R G →
        (∀ U, H F U → (F U ↔ G U)) → equal (Y F) (Y G) ∧ ∀ U, H F U ↔ H G U) ∧
      ∀ U, H off U ↔ level d R U ∧ ¬ equal (Y off) U
    let asks := fun d R h W =>
      ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ j T, SameRow Q j o → P j (fun _ => T)) →
        (∀ i j (B : ((X → X → Prop) → Prop) → Prop) Y Z V,
          rc_count Q e o i → IntrinsicSum Q i e j →
          (∀ F, binary d R F → B F ∨ ¬ B F) → P i Y → P i Z →
          (∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))) →
          P j V) → P h W
    let separates := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → equal (W off) (W F) → ¬ finds d R F
    let detects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → (equal (W off) (W F) ↔ ¬ finds d R F)
    let shuffle := fun d R (F G H J : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → ((F U ↔ H U) ∧ (G U ↔ J U)) ∨ ((F U ↔ J U) ∧ (G U ↔ H U))
    let balanced := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      (∀ F, binary d R F → SameViews Q (W F)) ∧
      ∀ F G H J, binary d R F → binary d R G → binary d R H → binary d R J →
        shuffle d R F G H J → equal (ReadThrough Q (W F) (W G)) (ReadThrough Q (W H) (W J))
    let indexed := fun d (F : (X → X → Prop) → Prop) =>
      ∃ I : X → (X → X → Prop) → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
        (∀ U, F U ↔ ∃ i, I i U) ∧
        ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
    let outputs := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) T =>
      ∃ F, binary d R F ∧ equal (W F) T
    let opposite := fun x y => ∃ a b c g,
      ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
      IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
    let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
    let paired := fun U => ReadThrough Q U (cross U)
    let across := fun (W : ((X → X → Prop) → Prop) → X → X → Prop) F => paired (W F)
    let target := fun S i j u v =>
      ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
    let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
    let forbid := fun d R (F : (X → X → Prop) → Prop) j =>
      level d R (target Q e j) ∧ ¬ F (target Q e j)
    let produces := fun d m R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∃ get : (X → X → Prop) → X → X → Prop,
        ∀ F, binary d R F → ∀ T, equal (W F) T →
          level m R (get T) ∧
          (finds m R (avoids (forbid d R F)) → avoids (forbid d R F) (get T))
    ∃ t name, IntrinsicSum Q e e t ∧ tags name ∧ rc_count Q e o o ∧
      ∀ n, rc_count Q e o n → ∃ d m j p,
        rpow_at Q e o t n d ∧ IntrinsicSum Q d d m ∧ IntrinsicSum Q n e j ∧
        IntrinsicSum Q d e p ∧ level d Q Q ∧
        ∀ R, SameViews Q R →
          (∀ W, produces d m R W →
            (∀ h, asks d R h W → ¬ ro_less Q e o h n ∧ (separates d R W → ro_less Q e o n h)) ∧
            ∀ G, binary d R G →
              (∀ F, binary d R F → (∀ U, level d R U → G U → ¬ F U) → equal (W off) (W F)) →
              (∃ A, level d R A ∧ ∀ U, level d R U → ¬ equal A U → G U) ∧
              (separates d R W → ∀ U, level d R U → G U)) ∧
          ∃ M Y H, walk t n d R M Y H ∧ chooses d R Y ∧ covers d R Y H ∧
            asks d R n Y ∧ produces d m R Y ∧ ¬ separates d R Y ∧ indexed d (outputs d R Y) ∧
            binary d R (H off) ∧ (∃ q, rc_count Q e o q ∧ IntrinsicSum Q q e d ∧ indexed q (H off)) ∧
            (∀ U, (H off U ∨ equal (Y off) U) ↔ level d R U) ∧
            asks d R j (report name Y) ∧ produces d m R (report name Y) ∧
            detects d R (report name Y) ∧ indexed p (outputs d R (report name Y)) ∧
            (balanced d R (report name Y) ↔ SameRow Q n o) ∧
            produces d m R (across (report name Y)) ∧ ¬ separates d R (across (report name Y)) ∧
            ∀ F, binary d R F →
              level m R (report name Y F) ∧
              equal (cross (across (report name Y) F)) (Y F) ∧
              (avoids (forbid d R F) (report name Y F) ↔ finds m R (avoids (forbid d R F))) := by
  intro equal move stage level stable binary finds sameOn off root marks choose query walk
  intro tags chooses report covers asks separates detects shuffle balanced indexed outputs
  intro opposite cross paired across target avoids forbid produces
  obtain ⟨t,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have ht := an_sum_axis w am_unit am_unit two
  obtain ⟨name,up,read⟩ := branch_report w ee face sq miss turn
  have tag : tags name := ⟨up,read⟩
  refine ⟨t,name,two,tag,rc_null am_refl,?_⟩
  intro n hn
  obtain ⟨d,_,power,_⟩ := rpow_total w ht hn
  have hd := (branch_power_cancel w two power).1
  obtain ⟨m,dd⟩ := (an_group w).reversible.toProbeSum.total d d
  obtain ⟨j,step⟩ := (an_group w).reversible.toProbeSum.total n e
  obtain ⟨p,next⟩ := (an_group w).reversible.toProbeSum.total d e
  refine ⟨d,m,j,p,power,dd,step,next,branch_unit_return w d hd,?_⟩
  intro R r
  have transfer := branch_lift_output w ee back face sq miss turn d m hd dd R r
  constructor
  · intro W given
    have out := (transfer W).mp given
    exact ⟨fun h path => branch_question_depth w ee face sq miss turn t n d two power R r h W path out,
      branch_required_reads w ee d R W out⟩
  obtain ⟨M,Y,H,tree⟩ := branch_walk w ee face sq miss turn t n d two power R r
  have run := branch_walk_reads w ee back face sq miss t two n d R M Y H tree
  have pick := branch_follow w ee n d R Y H run
  have kept := branch_visited w ee n d R Y H run
  obtain ⟨small,big⟩ := branch_follow_depth w ee name tag n d R Y H run
  obtain ⟨ok,count,add,_⟩ := branch_last_read w ee t n d two power R Y H pick kept name tag
  have idx := branch_index_level w ee t n d two power R r
  obtain ⟨onto,detect,num⟩ := branch_report_size w ee d p hd next R idx name tag Y pick
  have size : indexed d (outputs d R Y) := by
    obtain ⟨I,full,domain,faith⟩ := idx
    exact ⟨I,full,fun U => (onto U).trans (domain U),faith⟩
  obtain ⟨sy,sw,sp,ny,np,proof⟩ :=
    branch_report_return w ee back face sq miss turn d m hd dd R r name tag Y pick
  have law := branch_report_exchange w ee t n d two power R r name tag Y pick detect sw
  refine ⟨M,Y,H,tree,pick,kept,small,(transfer _).mpr sy,ny,size,ok,count,add,
    big j step,(transfer _).mpr sw,detect,num,law,(transfer _).mpr sp,np,?_⟩
  intro F f
  obtain ⟨u,_,h,x⟩ := proof F f
  exact ⟨u,h,x⟩

#print axioms branch_adaptive_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
