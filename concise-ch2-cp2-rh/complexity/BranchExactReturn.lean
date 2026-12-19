import BranchSingle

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

/-- On each terminal choose a hit of the original return. The resulting
    question forgets exactly the final split. Its earlier test has one
    accepting table up to agreement, so all earlier distinctions survive. -/
theorem branch_exact_return (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e)
    (supply : ∀ x, Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ i, Contact.A Q e i →
        (S x i ↔ ReadThrough Q T (ReadThrough Q S T) e i)) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let same := fun d (F : (X → X → Prop) → Prop) U V =>
      ∀ A, level d Q A → (F (ReadThrough Q A U) ↔ F (ReadThrough Q A V))
    let cut := fun t n d R (F : (X → X → Prop) → Prop) j k q h (G : (X → X → Prop) → Prop) =>
      IntrinsicSum Q j k n ∧ rpow_at Q e o t j q ∧ rpow_at Q e o t k h ∧ binary q R G ∧
      (∀ U, level d R U ↔ ∃ A, level q R A ∧ level h A U) ∧
      (∀ A, level q R A → ∀ U, level h A U → (F U ↔ G A)) ∧
      (∀ A B, level q R A → level q R B → (same q G A B ↔ equal A B)) ∧
      ∀ A B U V, level q R A → level q R B → level h A U → level h B V →
        (same d F U V ↔ equal A B)
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let lower := fun (F : (X → X → Prop) → Prop) R => ∃ U, root R U ∧ F U
    let ask := fun S j U => ReadThrough Q U (ReadThrough Q S U) e j
    ∀ t n l d m, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      IntrinsicSum Q n e l → IntrinsicSum Q d d m →
      ∀ R S, SameViews Q S → ∀ U, level m R U → ∃ j,
        ask S j U ∧ binary m R (ask S j) ∧
        ∃ k h, cut t l m R (ask S j) n k d h (lower (ask S j)) := by
  intro equal move stage level stable binary same cut root lower ask t n l d m two power nl dd R S s U u
  have hd := (branch_power_cancel w two power).1
  obtain ⟨v,a⟩ := (branch_project w d m hd dd R U).mp u
  let A := ReadThrough Q U U
  have z := views_product w.1 v (views_product w.1 s v)
  obtain ⟨j,hit⟩ := (branch_identify w ee z).1
  let F := ask S j
  have f := branch_return_entry w ee m R S s j
  have direct := (branch_direct_return w ee back face sq miss supply d m hd dd R S s e j).1
  have fixed := (branch_factor_test w ee back face sq miss d m hd dd R F f.1).2.1.mp direct
  obtain ⟨g,pass,desc⟩ := branch_descent w ee back face sq miss supply d m hd dd R F f fixed
  have peak := (pass A a U ⟨v,fun _ _ => Iff.rfl⟩).mp hit
  have test (B : X → X → Prop) (b : level d R B) (ok : lower F B) : ReadThrough Q S B e j := by
    obtain ⟨V,rt,p⟩ := ok
    obtain ⟨crossed,all⟩ := branch_cross_product w ee back face sq miss B S
      (branch_last Q e o d R B b) s
    exact (crossed e j).mp (((all V rt).2 e j).mp p)
  have only (B : X → X → Prop) (b : level d R B) (ok : lower F B) : equal A B := by
    have h := branch_last Q e o d R A a
    have i := branch_last Q e o d R B b
    have uniq := (branch_identify w ee (views_product w.1 s h)).2 e j (test A a peak)
    exact branch_cancel_table w ee s h i ((uniq _ (views_product w.1 s i)).mp (test B b ok))
  have sep := branch_single_context w ee d R (lower F) g.1 A a peak only
  have full := branch_full_cut w ee t n d two power R (lower F) g sep
  have read := (branch_erasure w ee back face sq miss d m hd dd R F f.1).mp fixed
  exact ⟨j,hit,f,branch_raise_cut w t n l d m two nl hd dd R F (lower F) read desc
    n o d e (lower F) full⟩

#print axioms branch_exact_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
