import BranchSpanHit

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

/-- If the second reading uses only the first, both levels must
    separately suffice. Conversely a reading on the smaller level
    can traverse both levels with its distinctions intact. -/
theorem branch_span_serial (w : rw_marked Q e o f M D P) (ee : Q e e) :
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
    let derives := fun d R (Y Z : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) → equal (Z F) (Z G)
    let common := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) (Y : (((X → X → Prop) → Prop) → X → X → Prop)) F A =>
      ∀ G, binary d R G → equal (Y F) (Y G) → finds m S (V G) → V G A
    let shared := fun d R m S V Y =>
      ∀ F, binary d R F → ∃ A, level m S A ∧ common d R m S V Y F A
    let via := fun d R m S V b =>
      ∃ Y, fits d R b Y ∧ visible d R Y ∧ shared d R m S V Y
    let serial := fun d R m S V b c =>
      ∃ Y Z, fits d R b Y ∧ visible d R Y ∧ fits d R c Z ∧
        derives d R Y Z ∧ shared d R m S V Z
    ∀ t i b j c, IntrinsicSum Q e e t → rpow_at Q e o t i b → rpow_at Q e o t j c →
      ∀ d R m S V, serial d R m S V b c ↔ via d R m S V b ∧ via d R m S V c := by
  intro equal move stage level stable binary sameOn finds fits visible derives common shared via
  intro serial
  intro t i b j c two first second d R m S V
  have hb := (branch_power_cancel w two first).1
  have hc := (branch_power_cancel w two second).1
  have ix := branch_index_level w ee t i b two first Q (views_self Q)
  have iy := branch_index_level w ee t j c two second Q (views_self Q)
  have pull (Y Z : (((X → X → Prop) → Prop) → X → X → Prop)) (keep : derives d R Y Z)
      (ok : shared d R m S V Z) : shared d R m S V Y := by
    intro F f
    obtain ⟨A,a,pass⟩ := ok F f
    exact ⟨A,a,fun G g eq => pass G g (keep F G f g eq)⟩
  constructor
  · rintro ⟨Y,Z,y,seen,z,keep,pass⟩
    exact ⟨⟨Y,y,seen,pull Y Z keep pass⟩,
      Z,z,fun F G f g eq => keep F G f g (seen F G f g eq),pass⟩
  rintro ⟨⟨Y,y,seeY,one⟩,Z,z,seeZ,other⟩
  have useY (le : ¬ ro_less Q e o c b) : serial d R m S V b c := by
    obtain ⟨U,u,out,back⟩ := branch_span_recode w b c hb hc le ix iy d R Y y
    exact ⟨Y,U,y,seeY,u,out,pull U Y back one⟩
  rcases ro_total w (rc_self w hb) (rc_self w hc) with eq|lt|gt
  · exact useY (fun less => ro_strict w less (am_rev eq))
  · exact useY (fun less => ro_strict w (ro_trans w lt less) am_refl)
  obtain ⟨U,u,out,back⟩ := branch_span_recode w c b hc hb
    (fun less => ro_strict w (ro_trans w less gt) am_refl) iy ix d R Z z
  exact ⟨U,Z,u,fun F G f g eq => out F G f g (seeZ F G f g eq),z,back,other⟩

#print axioms branch_span_serial
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
