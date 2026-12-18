import RHViewsFixed

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f : X}

theorem views_through (s : SameViews Q S) (xi : ∀ a, R x a ↔ Q i a) :
    ReadThrough Q R S x y ↔ S i y := by
  refine ⟨?_,fun iy => ⟨i,xi,iy⟩⟩
  rintro ⟨j,xj,jy⟩
  exact (views_equal s (x:=j) (y:=i) (fun t => (xj t).symm.trans (xi t)) y).mp jy

theorem views_through_column (r : SameViews Q R) (yj : ∀ a, Q a y ↔ S a j) :
    ReadThrough Q R S x j ↔ R x y := by
  constructor
  · rintro ⟨i,xi,ij⟩
    exact (xi y).mpr ((yj i).mpr ij)
  intro xy
  obtain ⟨i,xi⟩ := views_row (views_reverse r) x
  exact ⟨i,xi,(yj i).mp ((xi y).mp xy)⟩

theorem views_product (sym : ∀ a b, Q a b → Q b a)
    (r : SameViews Q R) (s : SameViews Q S) : SameViews Q (ReadThrough Q R S) := by
  have p := views_paired sym r
  have q := views_paired sym s
  have join := repeat_paired.mpr (sc_join (repeat_paired.mp p) (repeat_paired.mp q))
  obtain ⟨W,w,row,_⟩ := views_table sym join
  apply views_congr w
  intro x y
  obtain ⟨i,xi⟩ := p.1.1 x
  obtain ⟨j,ij⟩ := q.1.1 i
  exact (row x j ⟨i,xi,ij⟩ y).trans (ij y).symm |>.trans (views_through s xi).symm


theorem views_left_unit (z x : X) (R : X → X → Prop) (r : SameViews Q R) :
    ReadThrough Q Q R z x ↔ R z x :=
  views_through r (i:=z) (fun _ => Iff.rfl)

/-- Reading at Q recovers the entire output for admissible tables. -/
theorem views_right_unit (r : SameViews Q R) (z x : X) :
    ReadThrough Q R Q z x ↔ R z x :=
  views_through_column r (y:=x) (fun _ => Iff.rfl)

theorem views_commute_iff (t : SameViews Q T) (s : SameViews Q S) :
    (∀ x y, ReadThrough Q T S x y ↔ ReadThrough Q S T x y) ↔
    (∀ z x i j, (∀ a, S z a ↔ Q i a) → (∀ a, Q a x ↔ S a j) → (T z x ↔ T i j)) := by
  constructor
  · intro swap z x i j zi xj
    exact (views_through_column t xj).symm.trans ((swap z j).trans (views_through t zi))
  intro same z j
  obtain ⟨x,jx⟩ := views_row (views_transpose (views_reverse s)) j
  obtain ⟨i,zi⟩ := views_row (views_reverse s) z
  have xj : ∀ a, Q a x ↔ S a j := fun a => (jx a).symm
  exact (views_through_column t xj).trans ((same z x i j zi xj).trans (views_through t zi).symm)

/-- Composition is associative even for repeated row names. -/
theorem views_associate (r : SameViews Q R) (s : SameViews Q S) (t : SameViews Q T)
    (sym : ∀ a b, Q a b → Q b a) (x y : X) :
    ReadThrough Q (ReadThrough Q R S) T x y ↔ ReadThrough Q R (ReadThrough Q S T) x y := by
  obtain ⟨i,xi⟩ := views_row (views_reverse r) x
  obtain ⟨j,ij⟩ := views_row (views_reverse s) i
  have matchRow : ∀ a, ReadThrough Q R S x a ↔ Q j a :=
    fun a => (views_through s xi).trans (ij a)
  exact (views_through t matchRow).trans
    ((views_through (views_product sym s t) xi).trans (views_through t ij)).symm

theorem views_square_invariant (t : SameViews Q T) (s : SameViews Q S)
    (central : ∀ x y, ReadThrough Q T S x y ↔ ReadThrough Q S T x y)
    (zi : ∀ a, S z a ↔ Q i a) (xj : ∀ a, Q a x ↔ S a j)
    (iu : ∀ a, T i a ↔ Q u a) : ReadThrough Q T T z x ↔ T u j := by
  obtain ⟨v,zv⟩ := views_row (views_reverse t) z
  have vu : ∀ a, S v a ↔ Q u a := fun a => (views_through s zv).symm.trans
    ((central z a).trans ((views_through t zi).trans (iu a)))
  exact (views_through t zv).trans ((views_commute_iff t s).mp central v x u j vu xj)

/-- In a nonempty returning table the family is exactly the
    squares of its central elements, with equalities on all entries. -/
theorem views_center (ret : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ R, SameViews Q R ∧
        ∀ S, SameViews Q S → ∀ i j u, (∀ a, S z a ↔ Q i a) →
          (∀ a, Q a x ↔ S a j) → (∀ a, R i a ↔ Q u a) → R u j))
    (live : ∃ x y, Q x y) : ∀ R, SameViews Q R ↔ ∃ T, SameViews Q T ∧
      (∀ x y, R x y ↔ ReadThrough Q T T x y) ∧
      ∀ S, SameViews Q S → ∀ x y, ReadThrough Q T S x y ↔ ReadThrough Q S T x y := by
  have sym := (opposed_split (views_forward ret)).1
  intro R
  constructor
  · intro r
    obtain ⟨T,t,sq⟩ := views_root ret live r
    exact ⟨T,t,sq,fun S s => (views_commute_iff t s).mpr
      (fun _ _ _ _ => views_invariant ret t s)⟩
  rintro ⟨T,t,sq,_⟩
  exact views_congr (views_product sym t t) (fun x y => (sq x y).symm)


/-- The forward implication needs only generation of the views.
    Neither the existence of a unit nor any selection lemma is used. -/
theorem views_from_joint (once : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ R, SameViews Q R ∧ R z x))
    (generation : (∃ x y, Q x y) → ∀ R, SameViews Q R → ∃ T, SameViews Q T ∧
      (∀ x y, R x y ↔ ReadThrough Q T T x y) ∧
      ∀ S, SameViews Q S → ∀ x y, ReadThrough Q T S x y ↔ ReadThrough Q S T x y) :
    ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ R, SameViews Q R ∧
        ∀ S, SameViews Q S → ∀ i j u, (∀ a, S z a ↔ Q i a) →
          (∀ a, Q a x ↔ S a j) → (∀ a, R i a ↔ Q u a) → R u j) := by
  have sym := views_symmetry (Q:=Q)
    (fun z x o => Contact.Agree Q z x o ∨ ∃ R, SameViews Q R ∧ R z x) once
  intro x k t
  apply (once x k t).trans
  constructor
  · rintro ⟨o,d,z,zero,l,r,tz,quiet|⟨R,m,zx⟩⟩
    · exact ⟨o,d,z,zero,l,r,tz,.inl quiet⟩
    obtain ⟨T,n,sq,central⟩ := generation ⟨t,z,tz⟩ R m
    refine ⟨o,d,z,zero,l,r,tz,.inr ⟨T,n,?_⟩⟩
    intro S s i j u zi xj iu
    exact (views_square_invariant n s (central S s) zi xj iu).mp ((sq z x).mp zx)
  rintro ⟨o,d,z,zero,l,r,tz,quiet|⟨T,n,hit⟩⟩
  · exact ⟨o,d,z,zero,l,r,tz,.inl quiet⟩
  obtain ⟨u,zu⟩ := views_row (views_reverse n) z
  have ux := hit Q (views_self Q) z x u (fun _ => Iff.rfl) (fun _ => Iff.rfl) zu
  exact ⟨o,d,z,zero,l,r,tz,.inr ⟨_,views_product sym n n,u,zu,ux⟩⟩

/-- Entry return and family return characterize the same tables. -/
theorem views_criterion :
    ((∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ R, SameViews Q R ∧ R z x)) ∧
    ((∃ x y, Q x y) → ∀ R, SameViews Q R ↔ ∃ T, SameViews Q T ∧
      (∀ x y, R x y ↔ ReadThrough Q T T x y) ∧
      ∀ S, SameViews Q S → ∀ x y, ReadThrough Q T S x y ↔ ReadThrough Q S T x y)) ↔
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ R, SameViews Q R ∧
        ∀ S, SameViews Q S → ∀ i j u, (∀ a, S z a ↔ Q i a) →
          (∀ a, Q a x ↔ S a j) → (∀ a, R i a ↔ Q u a) → R u j)) := by
  refine ⟨fun h => views_from_joint h.1 (fun live R => (h.2 live R).mp),?_⟩
  intro ret
  have sym := (opposed_split (views_forward ret)).1
  refine ⟨?_,views_center ret⟩
  intro x k t
  apply (ret x k t).trans
  constructor
  · rintro ⟨o,d,z,zero,l,r,tz,quiet|⟨T,n,hit⟩⟩
    · exact ⟨o,d,z,zero,l,r,tz,.inl quiet⟩
    obtain ⟨u,zu⟩ := views_row (views_reverse n) z
    have ux := hit Q (views_self Q) z x u (fun _ => Iff.rfl) (fun _ => Iff.rfl) zu
    exact ⟨o,d,z,zero,l,r,tz,.inr ⟨_,views_product sym n n,u,zu,ux⟩⟩
  rintro ⟨o,d,z,zero,l,r,tz,quiet|⟨R,m,zx⟩⟩
  · exact ⟨o,d,z,zero,l,r,tz,.inl quiet⟩
  obtain ⟨T,n,sq,central⟩ := (views_center ret ⟨t,z,tz⟩ R).mp m
  refine ⟨o,d,z,zero,l,r,tz,.inr ⟨T,n,?_⟩⟩
  intro S s i j u zi xj iu
  exact (views_square_invariant n s (central S s) zi xj iu).mp ((sq z x).mp zx)

#print axioms views_through
#print axioms views_through_column
#print axioms views_product
#print axioms views_left_unit
#print axioms views_right_unit
#print axioms views_commute_iff
#print axioms views_associate
#print axioms views_square_invariant
#print axioms views_center
#print axioms views_from_joint
#print axioms views_criterion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
