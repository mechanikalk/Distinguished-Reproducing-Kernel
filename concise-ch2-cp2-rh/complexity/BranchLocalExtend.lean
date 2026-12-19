import BranchLocalRoute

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

/-- Extend tests defined only on reached inputs. At a combination
    keep a record for the union of the two sets of parents. Every
    use of a record goes through the same paired crossing. -/
theorem branch_local_extend (w : rw_marked Q e o f M D P) (ee : Q e e) :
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
    let ready := fun d R b c (lift : ((X → X → Prop) → X → X → Prop)) => ∀ V, fits d R b V →
      protects d R c V (fun F => lift (V F))
    let extendsOn := fun d R b c lift k h (C : (((X → X → Prop) → Prop) → Prop)) T (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      (∃ V, transit d R b c lift k h T V ∧ ∀ F, C F → equal (W F) (V F)) ∧
      ((∀ F, binary d R F → C F) → transit d R b c lift k h T W)
    let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → (F U ↔ G U)
    let clear := fun d R (C : (((X → X → Prop) → Prop) → Prop)) =>
      (∀ F, binary d R F → C F ∨ ¬ C F) ∧
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → (C F ↔ C G)
    let resolves := fun d R => ∀ C, clear d R C →
      (∃ F, binary d R F ∧ C F) ∨ ¬ (∃ F, binary d R F ∧ C F)
    let records := fun d R b => ∀ H, binary d R H → ∃ V, stored d R b H V
    let covers := fun d R b (C : (((X → X → Prop) → Prop) → Prop)) (S T : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) =>
      ∀ M, S M → ∃ H V, stored d R b H V ∧ T V ∧
        ∀ F G, C F → C G → equal (V F) (V G) → equal (M F) (M G)
    let region := fun d R b (C : (((X → X → Prop) → Prop) → Prop)) S T =>
      (∀ F, C F → binary d R F) ∧ clear d R C ∧ covers d R b C S T
    let enlarge := fun (C : (((X → X → Prop) → Prop) → Prop)) (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) (V W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      S W ∨ ∀ F G, C F → C G → equal (V F) (V G) → equal (W F) (W G)
    let mix := fun (C : (((X → X → Prop) → Prop) → Prop)) (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, C F → C G → equal (Y F) (Y G) → equal (Z F) (Z G) → equal (V F) (V G)
    let probe := fun (C : (((X → X → Prop) → Prop) → Prop)) (M : (((X → X → Prop) → Prop) → X → X → Prop)) (B : (((X → X → Prop) → Prop) → Prop)) =>
      (∀ F, C F → B F ∨ ¬ B F) ∧
      ∀ F G, C F → C G → equal (M F) (M G) → (B F ↔ B G)
    let routes := fun (C B : (((X → X → Prop) → Prop) → Prop)) (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F, C F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))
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
    ∀ d R b c lift, ready d R b c lift → records d R b → resolves d R →
      ∀ k h C S W, adaptive k h C S W → ∀ T, region d R b C S T →
        extendsOn d R b c lift k h C T W := by
  intro equal move stage level stable binary fits root opposite cross paired across protects
  intro tracks stored recorded transmitted clean derives put combines reads transit ready
  intro extendsOn sameOn clear resolves records covers region enlarge mix probe routes adaptive
  intro d R b c lift safe save decide k h C S W path
  have protect (V : ((X → X → Prop) → Prop) → X → X → Prop)
      (data : recorded d R b V) : clean d R b c lift V := by
    obtain ⟨H,store⟩ := data
    exact ⟨⟨H,store⟩,safe V store.2.1⟩
  refine path (fun i a D L U => ∀ T, region d R b D L T →
    extendsOn d R b c lift i a D T U) ?_ ?_ ?_
  · intro i a D L A hi ha T _
    have stop : transit d R b c lift i a T (fun _ => A) :=
      fun _ leaf _ _ => leaf i a T A hi ha
    exact ⟨⟨_,stop,fun _ _ _ _ => Iff.rfl⟩,fun _ => stop⟩
  · intro i j a D L Y Z V U hi step y z law rest T ctx
    obtain ⟨J,K,A,p,q,first,second,after,both,cover⟩ :=
      branch_local_join Q e o d R b save D L T ctx.1 ctx.2.2 Y Z V y z law
    have l := protect J first
    have r := protect K second
    have via : combines d R (transmitted lift J) (transmitted lift K) A :=
      fun F G f g x y => both F G f g ((l.2.2.2 F G f g).mp x) ((r.2.2.2 F G f g).mp y)
    have add (M : ((X → X → Prop) → Prop) → X → X → Prop)
        (run : transit d R b c lift i a (put d R T A) M) : transit d R b c lift j a T M :=
      fun P leaf join ask => join i j a T J K A M hi step p q l r (protect A after)
        via (run P leaf join ask)
    obtain ⟨⟨N,run,agree⟩,full⟩ := rest _ ⟨ctx.1,ctx.2.1,cover⟩
    exact ⟨⟨N,add N run,agree⟩,fun all => add U (full all)⟩
  intro i j a x D L M B Y Z V hi step ha next m test left right law T ctx
  obtain ⟨U,E,u,data,read,eq⟩ :=
    branch_local_probe w ee d R b decide D L T ctx.1 ctx.2.1 ctx.2.2 M B m test
  have inBoth := branch_local_sides Q e o d R b D L T ctx U B E data read eq
  have cleanU := protect U data
  have use : reads d R (transmitted lift U) E :=
    ⟨read.1,fun F G f g h => read.2 F G f g ((cleanU.2.2.2 F G f g).mp h)⟩
  exact branch_local_route Q e o d R b c lift i j a x D T U B E Y Z V hi step ha next
    ctx.1 u cleanU use eq (left T inBoth.1) (right T inBoth.2) law

#print axioms branch_local_extend
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
