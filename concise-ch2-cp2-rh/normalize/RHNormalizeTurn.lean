import RHNormalizeDense

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- If each live point has just one missing live contact and these
    opposites preserve contact, they pass the perpendicular test. -/
theorem normalize_turn (J : X → X)
    (sym : ∀ x y, Q x y → Q y x)
    (meet : ∀ x y i j, Q x i → Q y j → ∃ t, Q x t ∧ Q y t)
    (split : ∀ x, Origin Q x ∨ Q x x)
    (silent : ∀ x, ¬ Q (J x) x)
    (zero : ∀ x, Origin Q x → Origin Q (J x))
    (opp : ∀ x y, Q x x → Q y y → ¬ Q y x → y = J x)
    (edge : ∀ x y, Q (J x) (J y) ↔ Q y x) (x : X) : PathTurn Q f e x (J x) := by
  constructor
  · intro t xt hit
    rcases split x with z|xx
    · exact zero x z t hit
    obtain ⟨_,xi,ti⟩ := meet _ _ _ _ xx (sym _ _ hit)
    exact silent x ((rw_column sym (ge_touch (frame_direction.mp xt) xi ti)).mpr hit)
  intro i j h g miss a u v _ au iv
  have ii := (split i).resolve_left (fun z => z f h)
  have jj := (split j).resolve_left (fun z => z e g)
  have eq := opp i j ii jj (miss i (.inl (fun _ => Iff.rfl)))
  subst j
  exact ((normalize_dense_path meet au (J i)).symm.trans (edge x i)).trans
    (normalize_dense_path meet iv x)

/-- One point admits two incompatible unit readings. The two
    diagrams use the same corner, with different middle points. -/
theorem normalize_conflict (sym : ∀ x y, Q x y → Q y x)
    (meet : ∀ x y i j, Q x i → Q y j → ∃ t, Q x t ∧ Q y t)
    (ff : Q f f) (pp : Q p p) (pe : Q p e) (pf : Q p f)
    (qe : Q q e) (qf : Q q f) (ef : ¬ Q e f) (qp : ¬ Q q p) (z : Origin Q o) :
    LocalStep Q e f e o ∧ LocalStep Q e f e e := by
  have ep := sym _ _ pe
  have fp := sym _ _ pf
  have l : Contact.Agree Q p e f := normalize_read sym meet pp ⟨fun _ => fp,fun _ => ep⟩
  have r (x : X) : Contact.A Q x x := .inl (fun _ => Iff.rfl)
  exact ⟨⟨p,pe,pf,normalize_read sym meet ff
      ⟨fun h => (ef h).elim,fun h => (z f h).elim⟩,e,f,q,o,r e,fun _ _ => Iff.rfl,
      r f,l,qe,normalize_read sym meet ff ⟨fun _ => qf,fun _ => ff⟩,
      .inr (fun ⟨t,_,ot⟩ => z t ot),normalize_read sym meet pp
      ⟨fun h => (z p h).elim,fun h => (qp h).elim⟩,fun _ _ => Iff.rfl⟩,
    ⟨p,pe,pf,fun _ _ => Iff.rfl,e,f,p,e,r e,fun _ _ => Iff.rfl,r f,l,pe,
      normalize_read sym meet ff ⟨fun _ => pf,fun _ => ff⟩,
      r e,normalize_read sym meet pp ⟨fun _ => pp,fun _ => ep⟩,fun _ _ => Iff.rfl⟩⟩

#print axioms normalize_turn
#print axioms normalize_conflict
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
