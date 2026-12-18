import RHPolarAction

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

variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (ret : ∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)
include bare ret
variable (total : ∀ x, Origin Q x ∨ ∃ t, Q x t)
include total

omit ret in
/-- Any admissible action preserves every link, including a blank
    second argument. Arbitrary output names may be used. -/
theorem polar_motion (live : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
    (hit : ∃ i j, Q i j) (p : Contact.Paired Q H G)
    (ax : H a x) (by' : H b y) (cu : H c u) (dv : H d v)
    (l : ActiveLink Q a b c d) : ActiveLink Q x y u v :=
  affine_motion_images p cu dv l (fun _ _ ai bj =>
    affine_exact bare live hit total (affine_rename bare live hit
      (affine_motion_row p ax ai) (affine_motion_row p by' bj)))

omit ret total in
theorem polar_fixed_zero (zero : Origin Q o) (r : SameViews Q R) :
    ∀ i, R o i ↔ Q o i :=
  fun i => ⟨fun h => (polar_quiet bare zero r h).elim,fun h => (zero i h).elim⟩

/-- Subtract the two actions at the unit. Transport this one
    difference to every scalar by commutation with its action. -/
theorem polar_delta (zero : Origin Q o) (ee : Q e e) (t : SameViews Q T)
    (em : ∀ i, T e i ↔ Q m i) (en : ∀ i, T i e ↔ Q n i)
    (diff : ¬ Contact.Row Q m n) :
    ∃ D, SameViews Q D ∧ ∀ z u v w, Contact.A Q e z →
      (∀ i, T z i ↔ Q u i) → (∀ i, T i z ↔ Q v i) → (∀ i, D z i ↔ Q w i) →
      ActiveLink Q u v w o := by
  have sym := bare_symmetric bare
  have live := overlap_uniform_of_entry sym ret
  have hit : ∃ i j, Q i j := ⟨e,e,ee⟩
  have adj := polar_adj bare t
  obtain ⟨d,mn⟩ := affine_difference bare live hit total zero m n
  have ed := polar_axis_link bare live total ee (projection_flip mn)
    (((views_paired sym adj).1.2.2 en e).mp (.inl am_refl))
    (((views_paired sym t).1.2.2 em e).mp (.inl am_refl)) (polar_zero_axis zero e)
  obtain ⟨D,s,sd,_⟩ := pencil_transport bare ret ee ed
    ((total d).resolve_left (fun h => diff ((projection_zero bare zero mn).mp h)))
  refine ⟨D,s,?_⟩
  intro z u v w ez zu zv zw
  rcases total z with blank|present
  · have row {S : X → X → Prop} {a : X} (r : SameViews Q S) (za : ∀ i, S z i ↔ Q a i) :
        Contact.Row Q a o :=
      fun i => ⟨fun h => (polar_quiet bare blank r ((za i).mpr h)).elim,
        fun h => (zero i h).elim⟩
    exact affine_exact bare live hit total (affine_diagonals bare live hit
      (am_trans (row t zu) (am_rev (row adj zv))) (row s zw))
  obtain ⟨R,r,rz,_⟩ := pencil_transport bare ret ee ez present
  exact polar_motion bare total live hit (views_paired sym r)
    (polar_commuting bare live r t rz em zu)
    (polar_commuting bare live r adj rz en zv)
    (polar_commuting bare live r s rz sd zw) (polar_fixed_zero bare zero r) mn

/-- Polarization. Taking the difference of two cross terms
    cancels the reversed mixed entry. The remaining coefficient is
    invertible since the two actions differ on the unit. -/
theorem polar_compute (zero : Origin Q o) (ee : Q e e) (x y : X) :
    let value (x y z : X) := Contact.A Q e z ∧ ∀ R, SameViews Q R → (R y x ↔ R e z)
    ∃ z, value x y z := by
  intro value
  have sym := bare_symmetric bare
  have live := overlap_uniform_of_entry sym ret
  have hit : ∃ i j, Q i j := ⟨e,e,ee⟩
  have swap {i j k l : X} (h : ActiveLink Q i j k l) :=
    affine_interchange bare live hit total h
  obtain ⟨T,t,m,n,em,en,diff⟩ := polar_distinct bare ret total zero ee
  obtain ⟨D,s,delta⟩ := polar_delta bare ret total zero ee t em en diff
  have p := views_paired sym t
  have q := views_paired sym s
  obtain ⟨a,ya⟩ := p.1.1 y
  obtain ⟨h,eh,cross⟩ := polar_cross bare ret total zero ee x y
  obtain ⟨j,ej,other⟩ := polar_cross bare ret total zero ee x a
  obtain ⟨b,hb⟩ := p.1.1 h
  obtain ⟨c,bc⟩ := affine_difference bare live hit total zero b j
  obtain ⟨z,zc⟩ := q.1.2.1 c
  have ec := polar_axis_link bare live total ee (projection_flip bc)
    ej ((p.1.2.2 hb e).mp eh) (polar_zero_axis zero e)
  refine ⟨z,(q.1.2.2 zc e).mpr ec,polar_match bare total ret hit ?_⟩
  intro no
  apply polar_possible bare ret ee x y
  rintro ⟨i,xi⟩
  apply polar_possible bare ret ee y x
  rintro ⟨w,yw⟩
  obtain ⟨u,iu⟩ := p.1.1 i
  obtain ⟨v,iv⟩ := (views_paired sym (polar_adj bare t)).1.1 i
  obtain ⟨g,wg⟩ := p.1.1 w
  obtain ⟨l,il⟩ := q.1.1 i
  have act := polar_actions (e:=e) bare ret t
  have vj := other v g (act.2 x y i a v xi ya iv) (act.1 y x w a g yw ya wg)
  have ub := polar_motion bare total live hit p (polar_fixed_zero bare zero t)
    iu wg hb (cross i w xi yw)
  have bj := swap (active_join (active_rev (swap ub)) (swap vj))
  have lc := projection_unique bare (active_join (active_rev bj) (delta i u v l xi.1 iu iv il)) bc
  have iz : Contact.Row Q i z := by
    intro r
    obtain ⟨k,rk⟩ := q.2.1.1 r
    exact (q.2.2 il rk).trans ((lc k).trans (q.2.2 zc rk).symm)
  exact no (fun R r => (xi.2 R r).trans ((polar_read bare ret ee i z).mpr (fun t _ => iz t) R r))

#print axioms polar_motion
#print axioms polar_fixed_zero
#print axioms polar_delta
#print axioms polar_compute
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
