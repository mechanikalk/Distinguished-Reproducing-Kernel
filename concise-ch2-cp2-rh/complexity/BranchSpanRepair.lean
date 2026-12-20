import BranchSpanZero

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

/-- One binary reading supplied alongside the paired value restores
    every original distinction. The same reading works for all
    tasks that can use the original signal. -/
theorem branch_span_repair (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let fits := fun d R b (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → level b Q (W F)
    let visible := fun d R (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → equal (W F) (W G)
    let common := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) (Y : (((X → X → Prop) → Prop) → X → X → Prop)) F A =>
      ∀ G, binary d R G → equal (Y F) (Y G) → finds m S (V G) → V G A
    let shared := fun d R m S V Y =>
      ∀ F, binary d R F → ∃ A, level m S A ∧ common d R m S V Y F A
    let together := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)))
        (Y Z : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F, binary d R F → ∃ U, level m S U ∧ ∀ G, binary d R G →
        equal (Y F) (Y G) → equal (Z F) (Z G) → finds m S (V G) → V G U
    let opposite := fun x y => ∃ a b c g,
      ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
      IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
    let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
    let paired := fun U => ReadThrough Q U (cross U)
    let across := fun (W : ((X → X → Prop) → Prop) → X → X → Prop) F => paired (W F)
    ∀ t b c, IntrinsicSum Q e e t → rc_count Q e o b → IntrinsicSum Q b b c →
      ∀ d R Y, fits d R c Y → visible d R Y →
        ∃ Z, fits d R t Z ∧ visible d R Z ∧
          (∀ F G, binary d R F → binary d R G →
            (equal (Y F) (Y G) ↔ equal (across Y F) (across Y G) ∧ equal (Z F) (Z G))) ∧
          ∀ m S V, shared d R m S V Y → together d R m S V (across Y) Z := by
  intro equal move stage level stable binary sameOn finds fits visible common shared together
  intro opposite cross paired across
  intro t b c two hb twice d R Y fit seen
  obtain ⟨name,up,tag⟩ := branch_report w ee face sq miss turn
  let bit := fun U => equal U (name (ReadThrough Q U U) (Q e e))
  let Z := fun F => name Q (bit (Y F))
  have read := branch_span_tag w ee back face sq miss name ⟨up,tag⟩ b c hb twice
  have dec (F : (X → X → Prop) → Prop) (f : binary d R F) : bit (Y F) ∨ ¬ bit (Y F) :=
    (read.1 _ (fit F f)).2
  have yes : Q e e ∨ ¬ Q e e := .inl ee
  have lift (A : X → X → Prop) (a : SameViews Q A) := up A a _ yes
  have faith (A B : X → X → Prop) (a : SameViews Q A) (b : SameViews Q B) :
      equal (name A (Q e e)) (name B (Q e e)) ↔ equal A B :=
    ⟨fun eq => ((tag A B a b _ _ yes yes).mp eq).1,
      fun eq => (tag A B a b _ _ yes yes).mpr ⟨eq,Iff.rfl⟩⟩
  have split := (branch_span_bit w ee back face sq miss (fun A => name A (Q e e))
    ⟨lift,faith⟩ b c hb twice).2
  have compare (F G : (X → X → Prop) → Prop) (f : binary d R F) (g : binary d R G) :
      equal (Y F) (Y G) ↔ equal (across Y F) (across Y G) ∧ equal (Z F) (Z G) := by
    have live := branch_last Q e o c Q
    have square := ((branch_paired_reading w ee back face sq miss _
      (live _ (fit F f))).2.2.2 _ (live _ (fit G g))).2.1
    have test := tag Q Q (views_self Q) (views_self Q) _ _ (dec F f) (dec G g)
    refine (split _ _ (fit F f) (fit G g)).trans ?_
    exact ⟨fun h => ⟨square.mpr h.1,test.mpr ⟨fun _ _ => Iff.rfl,h.2⟩⟩,
      fun h => ⟨square.mp h.1,(test.mp h.2).2⟩⟩
  refine ⟨Z,?_,fun F G f g eq => ((compare F G f g).mp (seen F G f g eq)).2,compare,?_⟩
  · intro F f
    have he := rc_succ (rc_null am_refl) (((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1)
    exact (branch_root_level w e t he two Q _ _ (up Q (views_self Q) _ (dec F f))).mpr
      (branch_unit_return w e he)
  intro m S V share F f
  obtain ⟨A,a,ok⟩ := share F f
  exact ⟨A,a,fun G g l r => ok G g ((compare F G f g).mpr ⟨l,r⟩)⟩

#print axioms branch_span_repair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
