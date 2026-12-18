import RHReadingFamily
import RHActiveLink
import RHBeforeSelection

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f : X}

/-- Read all the contacts back in reverse. Symmetry follows
    before evaluating the final test or constructing any motions. -/
theorem views_symmetry (F : X → X → X → Prop)
    (ret : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z ∧ F z x o) :
    ∀ x y, Q x y → Q y x := by
  intro a b ab
  obtain ⟨o,d,c,_,l,r,bc,_⟩ := (ret a a b).mp ab
  obtain ⟨p,s,u,zero,left,right,cu,test⟩ := (ret b b c).mp bc
  obtain ⟨w,v,t,blank,m,rest⟩ := (ret a c u).mp cu
  have au := (ret a a u).mpr ⟨w,v,t,blank,active_join (active_join l r) m,rest⟩
  exact (ret b b a).mpr ⟨p,s,u,zero,left,right,au,test⟩

section Forward
variable (ret : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ R, SameViews Q R ∧
        ∀ S, SameViews Q S → ∀ i j u, (∀ a, S z a ↔ Q i a) →
          (∀ a, Q a x ↔ S a j) → (∀ a, R i a ↔ Q u a) → R u j))
include ret

/-- The old normalized comparison is now a conclusion. -/
theorem views_forward :
    ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A z i → B x j → H i u → G v j → Q u v) := by
  have sym := views_symmetry (Q:=Q) (fun z x o => Contact.Agree Q z x o ∨ ∃ R, SameViews Q R ∧
        ∀ S, SameViews Q S → ∀ i j u, (∀ a, S z a ↔ Q i a) →
          (∀ a, Q a x ↔ S a j) → (∀ a, R i a ↔ Q u a) → R u j) ret
  apply active_forward
  intro x k t
  apply (ret x k t).trans
  constructor
  · rintro ⟨o,d,z,zero,l,r,tz,test⟩
    exact ⟨o,d,z,zero,l,r,tz,test.imp_right (views_cross sym).mp⟩
  rintro ⟨o,d,z,zero,l,r,tz,test⟩
  exact ⟨o,d,z,zero,l,r,tz,test.imp_right (views_cross sym).mpr⟩

/-- A unit exists in exactly the nonempty case. At every unit one
    second mark works for both motions and for every direction. -/
theorem views_motion_laws :
    ((∃ x y, Q x y) ↔ ∃ e, Q e e) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    ∀ e, Q e e → ∃ f, Q f f ∧
      (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
      (∀ k x y u v, LocalStep Q e f x u → LocalStep Q e f y v →
        (Contact.Agree Q k x y ↔ Contact.Agree Q k u v)) ∧
      hs_perp_motion Q (PathTurn Q f e) ∧ PathTurn Q f e f e ∧
      ∀ x y, PathTurn Q f e x y ↔
        ∃ z u, PathTurn Q f e y z ∧ PathTurn Q f e z u ∧ PathTurn Q f e u x := by
  have old := views_forward ret
  obtain ⟨mark,point⟩ := before_selection_point old
  refine ⟨mark,point,?_⟩
  intro e ee
  obtain ⟨_,f,ff,_,_,each,agree,rot,fe,inv⟩ := before_selection_at old ee
  exact ⟨f,ff,each,agree,rot,fe,inv⟩

end Forward

theorem views_equivalent :
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ R, SameViews Q R ∧
        ∀ S, SameViews Q S → ∀ i j u, (∀ a, S z a ↔ Q i a) →
          (∀ a, Q a x ↔ S a j) → (∀ a, R i a ↔ Q u a) → R u j)) ↔
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A z i → B x j → H i u → G v j → Q u v)) := by
  refine ⟨views_forward,?_⟩
  intro old x k t
  have sym := (opposed_split old).1
  apply (active_equivalent.mpr old x k t).trans
  constructor
  · rintro ⟨o,d,z,zero,l,r,tz,test⟩
    exact ⟨o,d,z,zero,l,r,tz,test.imp_right (views_cross sym).mpr⟩
  rintro ⟨o,d,z,zero,l,r,tz,test⟩
  exact ⟨o,d,z,zero,l,r,tz,test.imp_right (views_cross sym).mp⟩

#print axioms views_symmetry
#print axioms views_forward
#print axioms views_motion_laws
#print axioms views_equivalent
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
