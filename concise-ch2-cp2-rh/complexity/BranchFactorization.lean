import BranchNewFactor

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

/-- Recover local factors from singleton responses and multiply
    them starting from the empty response. This gives the original
    map on every definite input when the exchange comparison holds. -/
theorem branch_factorization (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let choose := fun (p : Prop) (U V : X → X → Prop) i j => (p ∧ U i j) ∨ (¬ p ∧ V i j)
    let built := fun d R W =>
      ∀ P : (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ T, SameViews Q T → P (fun _ => T)) →
        (∀ A U V, level d R A → SameViews Q U → SameViews Q V →
          P (fun F => choose (F A) U V)) →
        (∀ Y Z, P Y → P Z → P (fun F => ReadThrough Q (Y F) (Z F))) → P W
    let shuffle := fun d R (F G H J : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → ((F U ↔ H U) ∧ (G U ↔ J U)) ∨ ((F U ↔ J U) ∧ (G U ↔ H U))
    let balanced := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      (∀ F, binary d R F → SameViews Q (W F)) ∧
      ∀ F G H J, binary d R F → binary d R G → binary d R H → binary d R J →
        shuffle d R F G H J → equal (ReadThrough Q (W F) (W G)) (ReadThrough Q (W H) (W J))
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∀ W,
        balanced d R W ↔ ∃ Y, built d R Y ∧ ∀ F, binary d R F → equal (Y F) (W F) := by
  intro equal move stage level stable binary choose built shuffle balanced t n d two power R r W
  constructor
  · intro law
    let off := fun _ : X → X → Prop => ¬ Q e e
    have zero : binary d R off :=
      ⟨fun _ _ _ => Iff.rfl,fun _ _ => .inr (fun h => h ee)⟩
    have hd := (branch_power_cancel w two power).1
    obtain ⟨lo,hi,prev⟩ := branch_bounds w d hd
    obtain ⟨Z,ok,none,full,ordered,next⟩ := branch_input_chain w ee t n d two power R r
    let part := fun i (F : (X → X → Prop) → Prop) U => Z i U ∧ F U
    have restrict (i : X) (bi : rc_count Q e o i ∧ ¬ ro_less Q e o d i)
        (F : (X → X → Prop) → Prop) (f : binary d R F) : binary d R (part i F) := by
      have z := ok i bi
      refine ⟨?_,?_⟩
      · intro U V uv
        have p := z.1 U V uv
        have q := f.1 U V uv
        exact ⟨fun h => ⟨p.mp h.1,q.mp h.2⟩,fun h => ⟨p.mpr h.1,q.mpr h.2⟩⟩
      intro U u
      rcases z.2 U u with p|no
      · rcases f.2 U u with q|q
        · exact .inl ⟨p,q⟩
        exact .inr (fun h => q h.2)
      exact .inr (fun h => no h.1)
    have congr := (branch_nested_inputs w ee d R W law).1
    have assemble : ∀ k, rc_count Q e o k → ¬ ro_less Q e o d k →
        ∃ Y, built d R Y ∧ ∀ F, binary d R F → equal (Y F) (W (part k F)) := by
      intro k hk
      refine rc_induct hk (fun i => ¬ ro_less Q e o d i →
        ∃ Y, built d R Y ∧ ∀ F, binary d R F → equal (Y F) (W (part i F))) ?_ ?_
      · intro i io lim
        have bi := branch_count_row w lo.1 (am_rev io)
        refine ⟨fun _ => W off,fun _ unit _ _ => unit _ (law.1 _ zero),?_⟩
        intro F f
        refine congr _ _ zero (restrict i ⟨bi,lim⟩ F f) ?_
        intro U u
        have si := ((ordered i o ⟨bi,lim⟩ lo).1.mpr io) U u
        exact ⟨fun h => (h ee).elim,fun h => (none U u (si.mp h.1)).elim⟩
      intro i j hi' ih step lim
      have bj := And.intro (rc_succ hi' step) lim
      have bi := (prev i j hi' step bj).1
      obtain ⟨A,a,no,add⟩ := next i j hi' step bj
      obtain ⟨Y,y,atI⟩ := ih bi.2
      obtain ⟨T,ratio,_⟩ := (branch_edge w ee).1 _ _ (law.1 _ zero)
        (law.1 _ (branch_table_test w ee d R A a))
      refine ⟨fun F => ReadThrough Q (Y F) (choose (F A) T Q),?_,?_⟩
      · intro P unit cell prod
        exact prod _ _ (y P unit cell prod) (cell A T Q a ratio.1 (views_self Q))
      intro F f
      have left := restrict i bi F f
      have right := restrict j bj F f
      have gate := branch_gate X (F A) (F A) T Q T Q
      rcases f.2 A a with yes|absent
      · have union (U : X → X → Prop) (u : level d R U) :
            part j F U ↔ part i F U ∨ equal A U := by
          constructor
          · rintro ⟨z,p⟩
            rcases (add U u).mp z with h|h
            · exact .inl ⟨h,p⟩
            exact .inr h
          rintro (⟨z,p⟩|eq)
          · exact ⟨(add U u).mpr (.inl z),p⟩
          exact ⟨(add U u).mpr (.inr eq),(f.1 A U eq).mp yes⟩
        have out := branch_new_factor w ee d R W law A a T ratio _ _ left right (fun h => no h.1) union
        have change := branch_product_congr (Q:=Q) (atI F f) (gate.1 yes)
        exact fun x z => (change x z).trans (out x z)
      have eq := congr _ _ left right (fun U u =>
        ⟨fun h => ⟨(add U u).mpr (.inl h.1),h.2⟩,fun h =>
          ⟨((add U u).mp h.1).resolve_right (fun au => absent ((f.1 A U au).mpr h.2)),h.2⟩⟩)
      have change := branch_product_congr (Q:=Q) (atI F f) (gate.2.1 absent)
      exact fun x z => (change x z).trans ((views_right_unit (law.1 _ left) x z).trans (eq x z))
    obtain ⟨Y,y,out⟩ := assemble d hd hi.2
    refine ⟨Y,y,?_⟩
    intro F f
    have eq := congr _ _ (restrict d hi F f) f (fun U u => ⟨fun h => h.2,fun h => ⟨full U u,h⟩⟩)
    exact fun i j => (out F f i j).trans (eq i j)
  rintro ⟨Y,y,eq⟩
  have b := branch_shuffle w ee d R Y y
  refine ⟨fun F f => views_congr (b.1 F f) (eq F f),?_⟩
  intro F G H J f g h j swap
  have p := branch_product_congr (Q:=Q) (eq F f) (eq G g)
  have q := branch_product_congr (Q:=Q) (eq H h) (eq J j)
  exact fun x z => (p x z).symm.trans ((b.2 F G H J f g h j swap x z).trans (q x z))

#print axioms branch_factorization
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
