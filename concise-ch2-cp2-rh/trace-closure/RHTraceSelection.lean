import RHTraceOrder
import RHTraceAlternating
import RHDirectionalSelection

set_option autoImplicit false
set_option genInjectivity false

noncomputable section
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.TraceClosure
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open TracePivot

variable {X : Type} {Q M D P : X → X → Prop} {e o f : X}
variable {w : rw_marked Q e o f M D P} {a b c d : Scalar w}
variable {ι : Type} {I : ι → Prop} {H : (ι → X → Prop) → X → Prop}

local infix:50 " ≐ " => TracePivot.eqv
local infixl:65 " +ᵣ " => TracePivot.add
local infixl:65 " -ᵣ " => TracePivot.sub
local infixl:70 " *ᵣ " => TracePivot.mul

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)

/-- A finite matrix on the recovered scalar axis. The characteristic
    polynomial, principal minors and traces are all computed from A. -/
def finite_laws (all : enumeration Q o I H) (A : ι → ι → Scalar w) (r : List ι) :=
  let d := coeff all A r
  let p := powers all A
  let u := principal A r []
  (∀ x, horner x d r.length ≐ laplace w (fun i j => x *ᵣ delta w all i j -ᵣ A i j) r r) ∧
  (∀ m, d m ≐ signs m (u m)) ∧ d 0 ≐ unit w ∧ (∀ m, r.length < m → d m ≐ zero w) ∧
  newton d p ∧
  (∀ m, numeral w (m+1) *ᵣ u (m+1) ≐ alternating u p m) ∧
  (u 1 ≐ p 0 ∧
   numeral w 2 *ᵣ u 2 ≐ u 1 *ᵣ p 0 -ᵣ p 1 ∧
   numeral w 3 *ᵣ u 3 ≐ u 2 *ᵣ p 0 -ᵣ (u 1 *ᵣ p 1 -ᵣ p 2) ∧
   numeral w 4 *ᵣ u 4 ≐ u 3 *ᵣ p 0 -ᵣ (u 2 *ᵣ p 1 -ᵣ (u 1 *ᵣ p 2 -ᵣ p 3))) ∧
  (∀ m i j, steps all A (delta w all) (m+1) i j ≐ steps all A A m i j) ∧
  (∀ m, r.length ≤ m → ∀ i j,
    convolution d (fun n => steps all A (delta w all) n i j) m ≐ zero w) ∧
  (∀ m, r.length ≤ m → p m ≐ zero w -ᵣ lower d p m) ∧
  (∀ B, (∀ i, i < r.length → p i ≐ powers all B i) →
    (∀ i, d i ≐ coeff all B r i) ∧ (∀ i, p i ≐ powers all B i)) ∧
  (∀ m, inRange (m+1) (newtonExpr m) ∧ evalExpr d p (newtonExpr m) ≐ zero w) ∧
  (∀ m, m < r.length → ∃ b, b *ᵣ numeral w (m+1) ≐ unit w ∧
    d (m+1) ≐ b *ᵣ (zero w -ᵣ convolution d p m)) ∧
  (∀ m, ∃ E, inRange r.length E ∧ evalExpr d p E ≐ p m)

theorem finite_matrix (all : enumeration Q o I H) (A : ι → ι → Scalar w)
    (r : List ι) (nd : r.Nodup) (cover : ∀ i, List.Mem i r) : finite_laws all A r :=
  ⟨characteristic all A r,principal_coefficient A all r nd,det_zero all A r nd,
   fun m gt => det_vanish all A r m gt r,matrix_newton all A r cover,
   newton_minors all A r nd cover,first_four all A r nd cover,positive_steps all A,
   cayley_hamilton all A r cover,matrix_recurrence all A r nd cover,
   fun B => matrix_finite all A B r nd cover,matrix_polynomial all A r nd cover⟩

/-- Every size occurs, including size zero. For arbitrary labels the sums
    and the list are interchangeable without altering any coefficient. -/
def trace_laws (w : rw_marked Q e o f M D P) :=
  (∀ n, ∃ I : Fin n → Prop, ∃ H, ∃ all : enumeration Q o I H, ∃ r : List (Fin n),
    r.Nodup ∧ (∀ i, List.Mem i r) ∧ r.length = n ∧
    ∀ A : Fin n → Fin n → Scalar w, finite_laws all A r) ∧
  ∀ (ι : Type) (I : ι → Prop) H (s : enumeration Q o I H),
    (∃ r : List ι, r.Nodup ∧ ∀ i, List.Mem i r) ∧
    ∀ r : List ι, r.Nodup → (∀ i, List.Mem i r) → ∀ A : ι → ι → Scalar w,
      finite_laws s A r ∧
      ∀ (J : ι → Prop) G (t : enumeration Q o J G) (l : List ι), l.Nodup →
        (∀ i, List.Mem i l) → (∀ m, powers s A m ≐ powers t A m) ∧
          (∀ m, coeff s A r m ≐ coeff t A l m)

theorem trace_all (w : rw_marked Q e o f M D P) : trace_laws w := by
  constructor
  · intro n
    obtain ⟨r,nd,cov,len⟩ := labels_size n
    obtain ⟨I,H,s⟩ := list_enumeration Q o r nd cov
    exact ⟨I,H,s,r,nd,cov,len,fun A => finite_matrix s A r nd cov⟩
  intro ι I H s
  refine ⟨all_labels s,?_⟩
  intro r nd cov A
  exact ⟨finite_matrix s A r nd cov,fun _ _ t l dl cl =>
    ⟨powers_order s t A,coeff_order s t A r l nd dl cov cl⟩⟩

theorem trace_from_solution {K L : X → X → X → Prop} (sol : rax_solution Q e K L) :
    ∃ o f M D P, ∃ w : rw_marked Q e o f M D P, Origin Q o ∧
      trace_laws w ∧ hs_member K L (trace_laws w) := by
  obtain ⟨o,f,M,D,P,w,_⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have laws := trace_all w
  exact ⟨o,f,M,D,P,w,ra_origin w,laws,(hs_member_rule sol _).mp laws⟩

/-- The very same two graphs record the input, the trace laws and
    the recording rule at every self-contacting reference. -/
theorem selected_traces (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e →
    let add (a x y : X) := ∃ o, Origin Q o ∧ ActiveLink Q o a x y
    let mul (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
      ∃ R, SameViews Q R ∧ (∀ t, R e t ↔ Q a t) ∧ (∀ t, R x t ↔ Q y t)
    let value (x y z : X) := Contact.A Q e z ∧ ∀ R, SameViews Q R → (R y x ↔ R e z)
    let S (z b a : X) := ∃ c d r, add e z c ∧ mul c c d ∧ mul c d r ∧ mul r b a
    let C (x y a : X) := ∃ z, value x y z ∧ S z e a
    let B (x y b : X) := ∃ z t o, value x y z ∧ Origin Q o ∧
      add z t o ∧ (S t b e ∨ (S t e o ∧ Origin Q b))
    rax_solution Q e C B ∧
    ∃ o f M D P, ∃ w : rw_marked Q e o f M D P, Origin Q o ∧ trace_laws w ∧
      hs_member C B (((∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) ∧ trace_laws w ∧ ∀ Z, Z ↔ hs_member C B Z) := by
  obtain ⟨hit,each⟩ := directional_select given
  refine ⟨hit,?_⟩
  intro e ee add mul value S C B
  obtain ⟨sol,_⟩ := each e ee
  obtain ⟨o,f,M,D,P,w,blank,laws,_⟩ := trace_from_solution sol
  exact ⟨sol,o,f,M,D,P,w,blank,laws,
    (hs_member_rule sol _).mp ⟨directional_recover sol ee,laws,hs_member_rule sol⟩⟩

/-- A nonempty example without an external scalar type or an input table. -/
theorem closed_traces :
    ∃ (X : Type) (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop),
    ∃ o f M D P, ∃ w : rw_marked Q e o f M D P, Q e e ∧ Origin Q o ∧
      rax_solution Q e K L ∧ trace_laws w ∧
      hs_member K L (((∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) ∧ trace_laws w ∧ ∀ Z, Z ↔ hs_member K L Z) := by
  obtain ⟨X,Q,given⟩ := directional_exists
  obtain ⟨⟨e,ee⟩,each⟩ := selected_traces given
  obtain ⟨sol,o,f,M,D,P,w,blank,laws,saved⟩ := each e ee
  exact ⟨X,Q,e,_,_,o,f,M,D,P,w,ee,blank,sol,laws,saved⟩

#print axioms finite_laws
#print axioms finite_matrix
#print axioms trace_laws
#print axioms trace_all
#print axioms trace_from_solution
#print axioms selected_traces
#print axioms closed_traces
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.TraceClosure
