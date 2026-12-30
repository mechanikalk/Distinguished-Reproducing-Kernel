import RHAffineMeasure

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w g h m n l : X}


/-- No support classification or choice of reference beyond the
    original entry hypotheses. The quantifiers of each law specify
    which outputs are given and which are produced. -/
theorem affine_entry_laws (entries : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)) :
    let add (a x y : X) := ∃ o, Origin Q o ∧ ActiveLink Q o a x y
    (∀ a b c d, ActiveLink Q a b c d → ¬ ¬ ActiveLink Q a c b d) ∧
    (∀ a x, ¬ ¬ ∃ y, add a x y) ∧
    (∀ a b c, add a b c → (∀ d, add a b d → Contact.Row Q c d) ∧
      (∀ d, add b a d → Contact.Row Q c d) ∧ (∀ d, add a d c → Contact.Row Q b d)) ∧
    (∀ a b c r s u v, add a b r → add r c u → add b c s → add a s v → Contact.Row Q u v) ∧
    (∀ o, Origin Q o → ∀ a b i j x, Q a i → Q b j →
      ∃ y z u v, ActiveLink Q x a y o ∧ ActiveLink Q x b z o ∧
        ActiveLink Q y b u o ∧ ActiveLink Q z a v o ∧ Contact.Row Q u v) ∧
    ∀ e, Q e e →
    let mul (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
      ∃ R, SameViews Q R ∧ (∀ t, R e t ↔ Q a t) ∧ (∀ t, R x t ↔ Q y t)
    ∀ a i, Contact.A Q e a → Q a i →
    ∀ x y z u v w t, Q x t → mul a x u → mul a y v → mul a z w →
      (add x y z ↔ add u v w) := by
  intro add
  obtain ⟨hit,bare,ret⟩ := entries
  have live := overlap_uniform_of_entry (bare_symmetric bare) ret
  refine ⟨fun _ _ _ _ => affine_exchange bare live hit,?_,affine_sum bare live hit,
    affine_associate bare live hit,?_,fun _ ee _ _ ea ai => affine_distribute bare ret ee ea ai⟩
  · intro a x no
    obtain ⟨i,j,ij⟩ := hit
    obtain ⟨o,_,_,zero,_⟩ := (bare i i j).mp ij
    exact affine_possible bare live ⟨i,j,ij⟩ zero a x (fun ⟨y,l⟩ => no ⟨y,o,zero,l⟩)
  intro o zero a b i j x ai bj
  obtain ⟨y,xa⟩ := projection_difference bare zero ai x
  obtain ⟨z,xb⟩ := projection_difference bare zero bj x
  obtain ⟨u,yb⟩ := projection_difference bare zero bj y
  obtain ⟨v,za⟩ := projection_difference bare zero ai z
  exact ⟨y,z,u,v,xa,xb,yb,za,affine_square bare live ai bj xa xb yb za⟩

/-- Acting at the unit, restricted to the unit axes, suffices
    to classify every row in the ambient geometry. -/
theorem affine_all_units (entries : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)) :
    (∀ e, Q e e →
    let mul (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
      ∃ R, SameViews Q R ∧ (∀ t, R e t ↔ Q a t) ∧ (∀ t, R x t ↔ Q y t)
    ∀ a, Contact.A Q e a → mul a e a) ↔
    (∀ x, Origin Q x ∨ ∃ t, Q x t) := by
  obtain ⟨hit,bare,ret⟩ := entries
  have live := overlap_uniform_of_entry (bare_symmetric bare) ret
  apply Iff.trans _ (affine_status bare live hit)
  exact ⟨fun unit e a ee ea => (affine_factor bare ret ee ea).1.mp (unit e ee a ea),
    fun dec e ee a ea => (affine_factor bare ret ee ea).1.mpr (dec e a ee ea)⟩

/-- Separate the arithmetic part of return from the existence of
    projections. Unit multiplication on each axis already yields the
    full additive group on rows and exact directional invariance. -/
theorem affine_arithmetic (entries : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)) :
    (∀ e, Q e e →
    let mul (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
      ∃ R, SameViews Q R ∧ (∀ t, R e t ↔ Q a t) ∧ (∀ t, R x t ↔ Q y t)
    ∀ a, Contact.A Q e a → mul a e a) →
    let add (a x y : X) := ∃ o, Origin Q o ∧ ActiveLink Q o a x y
    (∀ a x, ∃ y, add a x y ∧ ∀ v, add a x v → Contact.Row Q y v) ∧
    (∀ a b c, add a b c ↔ add b a c) ∧
    (∀ a b c u, (∃ r, add a b r ∧ add r c u) ↔ (∃ s, add b c s ∧ add a s u)) ∧
    (∀ o, Origin Q o → ∀ x, add o x x ∧ add x o x ∧ ∃ n, add x n o ∧ add n x o) ∧
    (∀ a x y u v k, add a x u → add a y v →
      (Contact.Agree Q k x y ↔ Contact.Agree Q k u v)) ∧
    (∀ x y, (¬ ¬ Q x y) → Q x y) := by
  intro unit add
  have total := (affine_all_units entries).mp unit
  obtain ⟨hit,bare,ret⟩ := entries
  obtain ⟨i,j,ij⟩ := hit
  obtain ⟨o,_,_,zero,_⟩ := (bare i i j).mp ij
  have hit : ∃ a b, Q a b := ⟨i,j,ij⟩
  have live := overlap_uniform_of_entry (bare_symmetric bare) ret
  have commute := affine_commute bare live hit total
  refine ⟨?_,commute,affine_associative bare live hit total zero,?_,
    affine_direction bare live hit total,fun _ _ => affine_contact bare live hit total⟩
  · intro a x
    obtain ⟨y,l⟩ := affine_total bare live hit total zero a x
    have h : add a x y := ⟨o,zero,l⟩
    exact ⟨y,h,(affine_sum bare live hit a x y h).1⟩
  intro w blank x
  have h : add x w x := ⟨w,blank,fun _ _ => Iff.rfl⟩
  obtain ⟨n,l⟩ := affine_difference bare live hit total blank w x
  have opp : add x n w := ⟨w,blank,l⟩
  exact ⟨(commute x w x).mp h,h,n,opp,(commute x n w).mp opp⟩

/-- Full return and a test of arithmetic and projection on just
    one unit direction have the same force under the entry equations. -/
theorem affine_reduction (entries : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)) :
    ((∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    ∃ i j, Q i j ∧ ∀ k x t, Q k k → (Contact.Row Q x i ∨ Contact.A Q k x) → Q x t →
        (∀ a, Contact.A Q k a → ¬ Q x a) ∨
        ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
          ∃ a, Contact.A Q k a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) k a) ↔
    ∃ e, Q e e ∧
    let mul (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
      ∃ R, SameViews Q R ∧ (∀ t, R e t ↔ Q a t) ∧ (∀ t, R x t ↔ Q y t)
    (∀ a, Contact.A Q e a → mul a e a) ∧
    (∀ k, Q k k → ∃ z, Contact.A Q e z ∧ Contact.Agree Q e k z) := by
  have axis := fun (e : X) (ee : Q e e) => affine_axis entries.2.1 entries.2.2 ee
  constructor
  · intro full
    obtain ⟨_,e,ee,tests⟩ := stable_full_iff.mp full
    exact ⟨e,ee,(axis e ee).mpr tests⟩
  rintro ⟨e,ee,laws⟩
  exact stable_full_iff.mpr ⟨entries,e,ee,(axis e ee).mp laws⟩

/-- The earlier selection input supplies every use of the unit law
    in the group proof, before either cubic graph has been selected. -/
theorem affine_full_group (given : (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    ∃ i j, Q i j ∧ ∀ k x t, Q k k → (Contact.Row Q x i ∨ Contact.A Q k x) → Q x t →
        (∀ a, Contact.A Q k a → ¬ Q x a) ∨
        ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
          ∃ a, Contact.A Q k a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) k a) :
    let add (a x y : X) := ∃ o, Origin Q o ∧ ActiveLink Q o a x y
    (∀ a x, ∃ y, add a x y ∧ ∀ v, add a x v → Contact.Row Q y v) ∧
    (∀ a b c, add a b c ↔ add b a c) ∧
    (∀ a b c u, (∃ r, add a b r ∧ add r c u) ↔ (∃ s, add b c s ∧ add a s u)) ∧
    (∀ o, Origin Q o → ∀ x, add o x x ∧ add x o x ∧ ∃ n, add x n o ∧ add n x o) ∧
    (∀ a x y u v k, add a x u → add a y v →
      (Contact.Agree Q k x y ↔ Contact.Agree Q k u v)) ∧
    (∀ x y, (¬ ¬ Q x y) → Q x y) := by
  obtain ⟨entries,all⟩ := stable_full_read given
  exact affine_arithmetic entries (fun _ ee =>
    ((affine_axis entries.2.1 entries.2.2 ee).mpr (all _ ee)).1)

/-- The earlier closed solution supplies all of these laws and
    records them without hypotheses. -/
theorem affine_closed :
    ∃ (X : Type) (Q : X → X → Prop) (e : X) (C B : X → X → X → Prop),
    Q e e ∧ rax_solution Q e C B ∧
    hs_member C B (((∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)) ∧
    (∃ e, Q e e ∧
    let mul (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
      ∃ R, SameViews Q R ∧ (∀ t, R e t ↔ Q a t) ∧ (∀ t, R x t ↔ Q y t)
    (∀ a, Contact.A Q e a → mul a e a) ∧
    (∀ k, Q k k → ∃ z, Contact.A Q e z ∧ Contact.Agree Q e k z)) ∧
    (let add (a x y : X) := ∃ o, Origin Q o ∧ ActiveLink Q o a x y
    (∀ a x, ∃ y, add a x y ∧ ∀ v, add a x v → Contact.Row Q y v) ∧
    (∀ a b c, add a b c ↔ add b a c) ∧
    (∀ a b c u, (∃ r, add a b r ∧ add r c u) ↔ (∃ s, add b c s ∧ add a s u)) ∧
    (∀ o, Origin Q o → ∀ x, add o x x ∧ add x o x ∧ ∃ n, add x n o ∧ add n x o) ∧
    (∀ a x y u v k, add a x u → add a y v →
      (Contact.Agree Q k x y ↔ Contact.Agree Q k u v)) ∧
    (∀ x y, (¬ ¬ Q x y) → Q x y)) ∧ ∀ Z, Z ↔ hs_member C B Z) := by
  obtain ⟨X,Q,e,C,B,ee,s,_⟩ := pencil_closed
  have full := pencil_recover s ee
  have entries := (stable_full_read full).1
  exact ⟨X,Q,e,C,B,ee,s,(hs_member_rule s _).mp
    ⟨entries,(affine_reduction entries).mp full,affine_full_group full,hs_member_rule s⟩⟩

#print axioms affine_entry_laws
#print axioms affine_all_units
#print axioms affine_arithmetic
#print axioms affine_reduction
#print axioms affine_full_group
#print axioms affine_closed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
