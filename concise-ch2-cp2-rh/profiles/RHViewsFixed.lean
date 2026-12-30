import RHViewsForward

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f : X}

theorem views_self (Q : X → X → Prop) : SameViews Q Q :=
  ⟨fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩

theorem views_substitute (h : ∀ x y, R x y ↔ S x y) (k : X) (p : X → Prop) :
    VisibleRows R k p → VisibleRows S k p := by
  rintro ⟨x,kx,row⟩
  exact ⟨x,views_by_columns (fun i => ⟨i,fun t => (h t i).symm⟩) kx,
    fun t => (h x t).symm.trans (row t)⟩

theorem views_congr (m : SameViews Q R) (h : ∀ x y, R x y ↔ S x y) : SameViews Q S := by
  have eq {A B : X → X → Prop} (ab : ∀ x y, A x y ↔ B x y) (k : X) (p : X → Prop) :
      VisibleRows A k p ↔ VisibleRows B k p :=
    ⟨views_substitute ab k p,views_substitute (fun x y => (ab x y).symm) k p⟩
  exact ⟨fun k p => (m.1 k p).trans (eq h k p),
    fun k p => (m.2 k p).trans (eq (fun x y => h y x) k p)⟩

section Reproduction
variable (ret : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ R, SameViews Q R ∧
        ∀ S, SameViews Q S → ∀ i j u, (∀ a, S z a ↔ Q i a) →
          (∀ a, Q a x ↔ S a j) → (∀ a, R i a ↔ Q u a) → R u j))
include ret

/-- Reading any table at the corresponding names in a second table
    preserves every entry. No particular unit is prescribed. -/
theorem views_invariant (m : SameViews Q R) (s : SameViews Q S)
    (zi : ∀ t, S z t ↔ Q i t) (xj : ∀ t, Q t x ↔ S t j) : R z x ↔ R i j := by
  have old := views_forward ret
  have joint := unitrow_joint.mp (axisread_extract (opposed_forward old))
  have sym := unitrow_symmetry joint
  have p := views_paired sym m
  obtain ⟨a,za⟩ := p.1.1 z
  obtain ⟨b,ib⟩ := p.1.1 i
  have useUnit {c d : X} (cd : Q c d) : Q a x ↔ Q b j := by
    obtain ⟨_,_,_,ee,_⟩ := unitrow_cover joint.2 cd
    exact (reread_invariant.mp (unitrow_order joint ee) _ _ (views_paired sym s)
      z x i j zi xj) _ _ p a b za ib
  exact (za x).trans (Iff.trans ⟨fun ax => (useUnit ax).mp ax,
    fun bj => (useUnit bj).mpr bj⟩ (ib j).symm)

/-- Any table with the specified views is the result of a repeated
    reading. The same witness works for the whole table at once. -/
theorem views_root (live : ∃ x y, Q x y) (m : SameViews Q R) :
    ∃ T, SameViews Q T ∧ ∀ x y, R x y ↔ ReadThrough Q T T x y := by
  have sym := (opposed_split (views_forward ret)).1
  obtain ⟨e,ee⟩ := (views_motion_laws ret).1.mp live
  have cells := (before_selection_tests (views_forward ret) ee).1
  obtain ⟨H,G,p,first,_,_,_⟩ := reread_square cells _ _ (views_paired sym m)
  obtain ⟨T,t,row,_⟩ := views_table sym p
  refine ⟨T,t,?_⟩
  intro x y
  obtain ⟨v,xv⟩ := views_row (views_reverse m) x
  obtain ⟨w,xw,wv⟩ := first x v xv
  have ans := (xv y).trans (row w v wv y).symm
  refine ⟨fun xy => ⟨w,row x w xw,ans.mp xy⟩,?_⟩
  rintro ⟨u,xu,uy⟩
  have uw : Contact.Row Q u w := fun b => (xu b).symm.trans (row x w xw b)
  exact ans.mpr ((views_equal t uw y).mp uy)

end Reproduction

#print axioms views_self
#print axioms views_substitute
#print axioms views_congr
#print axioms views_invariant
#print axioms views_root
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
