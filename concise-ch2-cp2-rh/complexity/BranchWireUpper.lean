import BranchWireInherit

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

/-- Return a parent, tag its success, or retain every answer. Use the
    actual outputs of the tagged report so that failure costs one more row. -/
theorem branch_wire_upper (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let indexed := fun d (F : (X → X → Prop) → Prop) =>
      ∃ I : X → (X → X → Prop) → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
        (∀ U, F U ↔ ∃ i, I i U) ∧
        ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
    let derives := fun d R (Y Z : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) → equal (Z F) (Z G)
    let represented := fun (S : ((X → X → Prop) → Prop)) A => ∃ U, S U ∧ equal A U
    let sends := fun d R (S : ((X → X → Prop) → Prop)) W =>
      ∃ Y : (((X → X → Prop) → Prop) → X → X → Prop), (∀ F, binary d R F → represented S (Y F)) ∧
        derives d R Y W
    let fitsSize := fun d R k W => ∃ S, indexed k S ∧ sends d R S W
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
    ∀ t n d m j b, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      IntrinsicSum Q d d m → IntrinsicSum Q d e j → rpow_at Q e o t d b →
      ∀ R, SameViews Q R →
        (∃ W, fitsSize d R d W ∧ produces d m R W) ∧
        (∃ W, fitsSize d R j W ∧ produces d m R W ∧ separates d R W) ∧
        (∃ W, fitsSize d R b W ∧ checksAll d m R W) := by
  intro equal move stage level stable binary indexed derives represented sends fitsSize finds off
  intro separates query target forbid avoids checksAll produces
  intro t n d m j b two power dd step count R r
  have hd := (branch_power_cancel w two power).1
  obtain ⟨name,up,tag⟩ := branch_report w ee face sq miss turn
  obtain ⟨pick,rule⟩ := branch_uniform_choice w ee back face sq miss turn t n d two power
  let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
    ∀ U, level d R U → (F U ↔ G U)
  let chooses := fun d R (Y : ((X → X → Prop) → Prop) → X → X → Prop) =>
    (∀ F, binary d R F → level d R (Y F) ∧ (F (Y F) ↔ finds d R F)) ∧
    ∀ F G, binary d R F → binary d R G → sameOn d R F G → equal (Y F) (Y G)
  let report := fun (name : (X → X → Prop) → Prop → X → X → Prop)
      (Y : ((X → X → Prop) → Prop) → X → X → Prop) F => name (Y F) (F (Y F))
  let Y := pick R
  have chooseY : chooses d R Y :=
    ⟨fun F f => ⟨(rule R F r f).1,(rule R F r f).2.1⟩,
      fun F G f g eq => (rule R F r f).2.2 R G (fun _ _ => Iff.rfl) g eq⟩
  obtain ⟨one,both,_⟩ :=
    branch_report_return w ee back face sq miss turn d m hd dd R r name ⟨up,tag⟩ Y chooseY
  have transfer := branch_lift_output w ee back face sq miss turn d m hd dd R r
  have idx := branch_index_level w ee t n d two power R r
  obtain ⟨_,det,size⟩ := branch_report_size w ee d j hd step R idx name ⟨up,tag⟩ Y chooseY
  refine ⟨⟨Y,⟨level d R,idx,Y,?_,fun _ _ _ _ eq => eq⟩,(transfer Y).mpr one⟩,
    ⟨report name Y,⟨_,size,report name Y,?_,fun _ _ _ _ eq => eq⟩,(transfer _).mpr both,
      fun F f => (det F f).mp⟩,?_⟩
  · exact fun F f => ⟨Y F,(chooseY.1 F f).1,fun _ _ => Iff.rfl⟩
  · exact fun F f => ⟨_,⟨F,f,fun _ _ => Iff.rfl⟩,fun _ _ => Iff.rfl⟩
  obtain ⟨M,bound,cmp,_⟩ :=
    branch_local_archive w ee back face sq miss turn t n d b two power count R r
  refine ⟨M,(branch_wire_size w ee t d b two count d R M).1.mp
    ⟨M,bound,fun _ _ _ _ eq => eq⟩,?_⟩
  exact (branch_common_check w ee back face sq miss turn d m hd dd R r M).mpr
    (fun F G f g => (cmp F G f g).mp)

#print axioms branch_wire_upper
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
