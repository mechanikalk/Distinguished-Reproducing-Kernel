import BranchScanWitness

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

/-- At the end of a full scan, squaring the returned table recovers
    a parent. The two roots keep a successful choice distinct from
    the fallback even when both use that same parent. -/
theorem branch_scan_report (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let selects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∃ get : (X → X → Prop) → X → X → Prop,
        ∀ F, binary d R F → ∀ T, equal (W F) T →
          level d R (get T) ∧ (finds d R F → F (get T))
    let detects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → (equal (W off) (W F) ↔ ¬ finds d R F)
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∀ A, level d R A →
        ∃ W, scans d R d W ∧ selects d R W ∧ detects d R W ∧
          ∀ F, binary d R F → SameViews Q (W F) := by
  intro equal move stage level stable binary finds off blank named cells supplied viaTable scans selects detects
  intro t n d two power R r A a
  have hd := (branch_power_cancel w two power).1
  obtain ⟨Z,path⟩ := branch_input_chain w ee t n d two power R r
  obtain ⟨name,root,cmp⟩ := branch_report w ee face sq miss turn
  let T := name A (¬ Q e e)
  let out := fun U => name U (Q e e)
  let get := fun V => ReadThrough Q V V
  obtain ⟨W,tree,read⟩ := branch_scan_prefix w ee back face sq miss d hd R Z path d
    (branch_bounds w d hd).2.1 T out
  have zero : binary d R off := ⟨fun _ _ _ => Iff.rfl,fun _ _ => .inr (fun h => h ee)⟩
  have base : equal (W off) T := by
    rcases read off zero with ⟨_,_,_,p,_⟩|h
    · exact (p ee).elim
    exact h.2
  have live := branch_last Q e o d R
  have neg : (¬ Q e e) ∨ ¬ (¬ Q e e) := .inr (fun h => h ee)
  have sound (F : (X → X → Prop) → Prop) (f : binary d R F) :
      SameViews Q (W F) ∧ ∀ V, equal (W F) V →
        level d R (get V) ∧ (finds d R F → F (get V)) := by
    have data : ∃ U, level d R U ∧ (finds d R F → F U) ∧
        ∃ b : Prop, (b ∨ ¬ b) ∧ equal (W F) (name U b) := by
      rcases read F f with ⟨U,u,_,p,eq⟩|⟨none,eq⟩
      · exact ⟨U,u,fun _ => p,Q e e,.inl ee,eq⟩
      refine ⟨A,a,?_,¬ Q e e,neg,eq⟩
      rintro ⟨U,u,p⟩
      exact (none U u (path.2.2.1 U u) p).elim
    obtain ⟨U,u,pass,b,h,eq⟩ := data
    obtain ⟨v,square⟩ := root U (live U u) b h
    refine ⟨views_congr v (fun i j => (eq i j).symm),?_⟩
    intro V same
    have moveV : equal (name U b) V := fun i j => (eq i j).symm.trans (same i j)
    have backV : equal U (get V) := fun i j =>
      (square i j).symm.trans (branch_product_congr (Q:=Q) moveV moveV i j)
    exact ⟨branch_change Q e o d R _ _ u backV,fun hit => (f.1 _ _ backV).mp (pass hit)⟩
  refine ⟨W,tree,⟨get,fun F f => (sound F f).2⟩,?_,fun F f => (sound F f).1⟩
  intro F f
  rcases read F f with ⟨U,u,_,p,eq⟩|⟨none,eq⟩
  · have apart : ¬ equal (W off) (W F) := by
      intro same
      have tag := cmp A U (live A a) (live U u) (¬ Q e e) (Q e e) neg (.inl ee)
      have both := tag.mp (fun i j => (base i j).symm.trans ((same i j).trans (eq i j)))
      exact both.2.mpr ee ee
    exact ⟨fun h => (apart h).elim,fun no => (no ⟨U,u,p⟩).elim⟩
  refine ⟨?_,fun _ i j => (base i j).trans (eq i j).symm⟩
  rintro _ ⟨U,u,p⟩
  exact none U u (path.2.2.1 U u) p

#print axioms branch_scan_report
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
