import RHReachSilence

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}


/-- A reference silent at the unit serves as a common middle
    point for any two live members of the unit direction. -/
theorem reach_side (fork : ∀ a i x t, Contact.A Q e a → Q a i → Q x t →
      (∃ j, Q a j ∧ Q x j) ∨ Contact.A Q e x) (fs : Q f s) (away : ¬ Contact.A Q e f)
    (ai : Q a i) (xt : Q x t) (ea : Contact.A Q e a) :
    ∃ z j l, Q a j ∧ Q z j ∧ Q z l ∧ Q x l := by
  rcases fork _ _ _ _ ea ai xt with ⟨j,aj,xj⟩|ex
  · exact ⟨a,j,j,aj,aj,aj,xj⟩
  obtain ⟨j,aj,fj⟩ := (fork _ _ _ _ ea ai fs).resolve_right away
  obtain ⟨l,xl,fl⟩ := (fork _ _ _ _ ex xt fs).resolve_right away
  exact ⟨f,j,l,aj,fj,fl,xl⟩

/-- Every two live rows are connected through at most two
    shared contacts. No global path has yet been constructed. -/
theorem reach_bridge (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v)
    (bad : ∃ x y, Q x y ∧ ¬ Q x x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (zero : Origin Q o) (ee : Q e e)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v))
    (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) : ∀ a i x t, Q a i → Q x t → ∃ z j l, Q a j ∧ Q z j ∧ Q z l ∧ Q x l := by
  have fork : ∀ a i x t, Contact.A Q e a → Q a i → Q x t →
      (∃ j, Q a j ∧ Q x j) ∨ Contact.A Q e x :=
    fun _ _ _ _ => reach_fork sym flat reg target bad resolve zero ee law eq
  obtain ⟨f,s,fs,same⟩ := eq e o
  have miss (b : X) (fb : Contact.A Q f b) (eb : Q e b) := zero b ((same b fb).mp eb)
  have away := reach_off sym flat reg target ee miss (.inl am_refl) (.inl am_refl) ee fs
  intro a i x t ai xt
  rcases fork _ _ _ _ (.inl am_refl) ee ai with ⟨j,ej,aj⟩|ea
  · rcases fork _ _ _ _ (.inl am_refl) ee xt with ⟨l,el,xl⟩|ex
    · exact ⟨e,j,l,aj,ej,el,xl⟩
    obtain ⟨z,l,r,xl,zl,zr,ar'⟩ := reach_side fork fs away xt ai ex
    exact ⟨z,r,l,ar',zr,zl,xl⟩
  exact reach_side fork fs away ai xt ea

/-- Move a single shared contact and its incident row by applying
    test transport to the two ends in order. -/
theorem reach_extend (sym : ∀ x y, Q x y → Q y x)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i) (ab : Contact.A Q a b)
    (bj : Q b j) (ai : Q a i) (xi : Q x i) :
    ∃ u s, SharedContact Q a b x u ∧ Q u s := by
  obtain ⟨s,is',bs⟩ := reg _ _ _ _ ai bj ab
  obtain ⟨u,xu,su⟩ := reg _ _ _ _ (sym _ _ xi) (sym _ _ bs) is'
  exact ⟨u,s,⟨xu,i,s,ai,xi,is',bs,sym _ _ su⟩,sym _ _ su⟩

/-- At every pair of live parameters on one direction, the point
    formula has an output for every input, including blanks. -/
theorem reach_total (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (cases : ∀ x, Origin Q x ∨ ∃ t, Q x t)
    (span : ∀ a i x t, Q a i → Q x t → ∃ z j l, Q a j ∧ Q z j ∧ Q z l ∧ Q x l) (ab : Contact.A Q a b)
    (ai : Q a i) (bj : Q b j) (x : X) :
    ∃ u, ContactPath Q a b x u := by
  rcases cases x with blank|⟨t,xt⟩
  · exact ⟨x,fun _ => Iff.rfl,.inl ⟨blank,blank⟩⟩
  obtain ⟨z,r,l,ar',zr,zl,xl⟩ := span _ _ _ _ ai xt
  obtain ⟨c,d,one,cd⟩ := reach_extend sym reg ab bj ar' zr
  obtain ⟨u,s,two,us⟩ := reach_extend sym reg one.1 cd zl xl
  have line := flat _ _ _ _ xt us two.1
  exact ⟨u,fun k => ⟨fun kx => local_incidence ((line k).mp (local_incidence kx)),
    fun ku => local_incidence ((line k).mpr (local_incidence ku))⟩,.inr ⟨z,c,one,two⟩⟩

/-- The shortened gap law implies the former coverage law. The
    exchange test at e is not used. -/
theorem reach_gap (sym : ∀ x y, Q x y → Q y x)
    (point : ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o)
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x z i u v, Q x i → Q z i → ContactPath Q a k x u → ContactPath Q a k z v →
        ∃ j, (∀ l, Contact.A Q l i → Contact.A Q l j) ∧ Q u j ∧ Q v j)
    (bad : ∃ x y, Q x y ∧ ¬ Q x x) (ee : Q e e)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v))
    (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k := by
  have flat := reach_flat sym gap
  have reg := reach_transfer sym gap
  have target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v :=
    fun _ _ => report_internal (cancel_fixed point) resolve
  have span : ∀ a i x t, Q a i → Q x t → ∃ z j l, Q a j ∧ Q z j ∧ Q z l ∧ Q x l := by
    obtain ⟨x,t,xt,no⟩ := bad
    obtain ⟨o,z⟩ := report_null sym point resolve eq xt no
    exact reach_bridge sym flat reg target ⟨x,t,xt,no⟩ resolve z ee law eq
  intro k y t s kt ys off
  obtain ⟨a,ya,keep⟩ := gap k y t s kt ys off
  refine ⟨a,ya,?_,keep⟩
  have ak := local_incidence ((ya.1 k).mp (.inr off))
  rcases ya.2 with ⟨blank,_⟩|⟨_,_,_,_,_,i,_,_,_,_,ai⟩
  · exact (blank s ys).elim
  exact reach_total sym flat reg (reach_cases point resolve) span ak ai kt

#print axioms reach_side
#print axioms reach_bridge
#print axioms reach_extend
#print axioms reach_total
#print axioms reach_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
