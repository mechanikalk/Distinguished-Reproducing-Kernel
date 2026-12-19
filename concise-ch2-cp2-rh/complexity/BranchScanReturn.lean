import BranchScanCross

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

/-- Exact depths for returning through paired tables when each
    input entry is fixed by one answer. Returning a witness may omit
    one parent. Even recognizing failure alone needs every parent. -/
theorem branch_scan_return (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let off := fun _ : X → X → Prop => ¬ Q e e
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let cells := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → ∀ i j, ∃ A, level d R A ∧
        ∀ G, binary d R G → (F A ↔ G A) → (W F i j ↔ W G i j)
    let supplied := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → named (W F)
    let viaTable := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
      (∀ F, binary d R F → B F ∨ ¬ B F) ∧
      ∃ W, supplied d R W ∧ cells d R W ∧
        ∀ F G, binary d R F → binary d R G → equal (W F) (W G) → (B F ↔ B G)
    let scans := fun d R h W =>
      ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ j T, rc_count Q e o j → P j (fun _ => T)) →
        (∀ i j (B : ((X → X → Prop) → Prop) → Prop) Y Z V,
          rc_count Q e o i → IntrinsicSum Q i e j →
          viaTable d R B → P i Y → P i Z →
          (∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))) →
          P j V) → P h W
    let opposite := fun x y => ∃ a b c g,
      ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
      IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
    let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
    let paired := fun U => ReadThrough Q U (cross U)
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
    let separates := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → equal (W off) (W F) → ¬ finds d R F
    let detects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → (equal (W off) (W F) ↔ ¬ finds d R F)
    let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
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
    ∃ t, IntrinsicSum Q e e t ∧ rc_count Q e o o ∧
      ∀ n, rc_count Q e o n → ∃ d m p, rpow_at Q e o t n d ∧ IntrinsicSum Q d d m ∧
        rc_count Q e o p ∧ IntrinsicSum Q p e d ∧ level d Q Q ∧
        ∀ R, SameViews Q R →
          (viaPair d R (fun F => ¬ finds d R F) ↔ SameRow Q n o) ∧
          (∀ h W, scans d R h W ↔ returnsViaPair d R h W) ∧
          (∀ h W, returnsViaPair d R h W →
            (produces d m R W → ¬ ro_less Q e o h p) ∧
            (separates d R W → ¬ ro_less Q e o h d)) ∧
          (∃ A W, level d R A ∧ returnsViaPair d R p W ∧ produces d m R W ∧
            (∀ F, binary d R F → level d R (W F)) ∧ equal (W off) (W (equal A)) ∧
            ¬ separates d R W) ∧
          ∃ W, returnsViaPair d R d W ∧ produces d m R W ∧ detects d R W ∧
            ∀ F, binary d R F → SameViews Q (W F) := by
  intro equal move stage level stable binary finds off blank named cells supplied viaTable scans
  intro opposite cross paired viaPair returnsViaPair separates detects query target avoids forbid produces
  obtain ⟨t,two⟩ := (an_group w).reversible.toProbeSum.total e e
  refine ⟨t,two,rc_null am_refl,?_⟩
  intro n hn
  obtain ⟨d,_,power,_⟩ := rpow_total w (an_sum_axis w am_unit am_unit two) hn
  have hd := (branch_power_cancel w two power).1
  obtain ⟨m,dd⟩ := (an_group w).reversible.toProbeSum.total d d
  rcases rc_cases hd with zero|⟨p,hp,next⟩
  · exact ((branch_positive_power w (ro_rise w (ro_unit w).1 (ro_unit w) two) power).2 zero).elim
  refine ⟨d,m,p,power,dd,hp,next,branch_unit_return w d hd,?_⟩
  intro R r
  have transfer := branch_lift_output w ee back face sq miss turn d m hd dd R r
  have path := branch_scan_cross w ee back face sq miss d R
  obtain ⟨A,Y,a,route,pick,live,same,missed⟩ :=
    branch_scan_witness w ee back face sq miss t n d p two power hp next R r
  obtain ⟨W,report,select,detect,view⟩ :=
    branch_scan_report w ee back face sq miss turn t n d two power R r A a
  refine ⟨?_,path,?_,⟨A,Y,a,(path p Y).mp route,(transfer Y).mpr pick,live,same,missed⟩,
    W,(path d W).mp report,(transfer W).mpr select,detect,view⟩
  · obtain ⟨_,_,single,_,_,_,_,_,bit,_⟩ :=
      branch_compare_inputs w ee back face sq miss turn t n d m two power dd R r A a
    have dec (F : (X → X → Prop) → Prop) (f : binary d R F) :
        (¬ finds d R F) ∨ ¬ (¬ finds d R F) := by
      obtain ⟨b,eq,_⟩ := bit F f
      rcases b with yes|no
      · exact .inl (eq.mp yes)
      exact .inr (fun h => no (eq.mpr h))
    exact (branch_paired_unit w ee back face sq miss d R _ dec).1.symm.trans single
  intro h V steps
  have run := (path h V).mpr steps
  refine ⟨?_,branch_scan_failure w ee back face sq miss t n d two power R r h V run⟩
  intro out
  obtain ⟨hh,H,test,_,keep,k,hk,le,idx⟩ := branch_scan_support w ee back face sq miss d R h V run
  exact (branch_certificate_depth w ee t n d p two power hp next R r V
    ((transfer V).mp out) H test keep k h hk hh idx le).1

#print axioms branch_scan_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
