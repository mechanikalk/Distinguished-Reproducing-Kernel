import RHOverlap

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

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool}
variable {A B C E F G H I J N R S T U V W Y Z : X}

def BoundLaws (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) :=
  (∀ a n, NormAt Q e o a n →
    ((∃ g, IntrinsicSum Q n g e ∧ ro_real_square Q e o g) ↔
      ∃ b x c y, hs_pair Q e o true b x b x e ∧ hs_pair Q e o true c y c y e ∧
        hs_pair Q e o true b x c y a)) ∧
  (∀ a n b m, NormAt Q e o a n → NormAt Q e o b m →
    ((∃ u, NormAt Q e o u e ∧ am_mul Q e o u a b) ↔ n = m)) ∧
  (∀ t, (∃ g, IntrinsicSum Q e g t ∧ ro_real_square Q e o g) ↔
      ∃ x q, rball Q e o o ∧ rball Q e o x ∧ hs_read Q e o false e o e x q t) ∧
  ∀ x y,
    (∀ i j a b, K x x i → K y y j → K x y a → K y x b → CellBound Q e o x y i j a b) ∧
    (∃ d, (∀ v, TableGap Q K x y v ↔ v = d) ∧ ro_real_square Q e o d ∧ (d = o ↔ SameRow Q x y)) ∧
    (∃ q t u v n, hs_read Q e o true e x e y q t ∧
      Amplitude Q e o (fun i j => hs_pair Q e o true e i e j) x y u ∧
      NormAt Q e o u t ∧ hs_cube Q e o u v ∧ (∀ a, Amplitude Q e o K x y a ↔ a = v) ∧
      NormAt Q e o v n ∧ hs_cube Q e o t n) ∧
    (rball Q e o x → rball Q e o y →
      (∀ i j a b, L x x i → L y y j → L x y a → L y x b → CellBound Q e o x y i j a b) ∧
      (∃ d, (∀ v, TableGap Q L x y v ↔ v = d) ∧ ro_real_square Q e o d ∧ (d = o ↔ SameRow Q x y)) ∧
      ∃ q t u r v m n, hs_read Q e o false e x e y q t ∧
        Amplitude Q e o (fun i j => hs_pair Q e o false e i e j) x y u ∧
        NormAt Q e o u t ∧ hs_cube Q e o u r ∧ am_mul Q e o r v e ∧
        (∀ a, Amplitude Q e o L x y a ↔ a = v) ∧
        NormAt Q e o v n ∧ hs_cube Q e o t m ∧ am_mul Q e o m n e)

theorem bound_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) : BoundLaws Q e o K L := by
  have kt : ∀ x y, ∃ z, K x y z := by
    intro x y
    obtain ⟨z,h,_⟩ := (ac_total w x y).1
    exact ⟨z,(k' x y z).mpr h⟩
  have lt : ∀ x y, ∃ z, L x y z := by
    intro x y
    obtain ⟨z,h,_⟩ := (ac_total w x y).2
    exact ⟨z,(l' x y z).mpr h⟩
  refine ⟨fun _ _ => compact_packet w,fun _ _ _ _ => unit_orbit w pin,fun _ => ball_range w,?_⟩
  intro x y
  have cells := fun i j a b => compact_cells w (x:=x) (y:=y) (i:=i) (j:=j) (a:=a) (b:=b) k'
  obtain ⟨q,t,h⟩ := hs_affine_compact w x y
  obtain ⟨u,v,n,val⟩ := compact_overlap w pin k' h
  refine ⟨cells,table_gap w pin kt (compact_entries w k').2.1 cells,⟨q,t,u,v,n,h,val⟩,?_⟩
  intro bx by'
  have pair := fun i j a b => partner_cells w (i:=i) (j:=j) (a:=a) (b:=b) l' bx by'
  obtain ⟨q,t,h,_⟩ := hs_affine_ball w bx by'
  obtain ⟨u,r,v,m,n,val⟩ := partner_overlap w pin l' bx by' h
  exact ⟨pair,table_gap w pin lt (partner_entries w l').2.1 pair,⟨q,t,u,r,v,m,n,h,val⟩⟩

theorem bounds_from_datum (h : Concise.ContactInput.datum Q) :
    ∃ e o K L, Origin Q o ∧ hs_shared Q e K L ∧ BoundLaws Q e o K L ∧
      hs_member K L (BoundLaws Q e o K L) := by
  obtain ⟨e,K,L,sol,pin⟩ := hs_exact_criterion.mp h
  obtain ⟨o,_,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have law := bound_laws w pin k' l'
  exact ⟨e,o,K,L,ra_origin w,hs_at_pair sol pin,law,(hs_member_rule sol _).mp law⟩

theorem bound_model :
    ∃ X : Type, ∃ Q : X → X → Prop, Concise.ContactInput.datum Q ∧
    ∃ e o K L, Origin Q o ∧ hs_shared Q e K L ∧ BoundLaws Q e o K L ∧
      hs_member K L (BoundLaws Q e o K L) := by
  obtain ⟨X,Q,_,_,_,h,_⟩ := hs_response_exists
  exact ⟨X,Q,h,bounds_from_datum h⟩

#print axioms BoundLaws
#print axioms bound_laws
#print axioms bounds_from_datum
#print axioms bound_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
