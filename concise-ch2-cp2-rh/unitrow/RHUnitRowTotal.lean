import RHUnitRowDiagonal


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

/-- Read a point on a unit direction containing the live reference.
    A blank value gives silence along the entire reference direction. -/
theorem unitrow_visible (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) (kt : Q k t) (x : X) :
    (∃ i, Q x i) ∨ ∀ i, Contact.A Q k i → ¬ Q x i := by
  have sym := unitrow_symmetry h
  obtain ⟨e,_,_,ee,ek,_⟩ := unitrow_cover h.2 kt
  obtain ⟨_,_,p,hit⟩ := unitrow_reach h.1 ee kt ek
  obtain ⟨a,r⟩ := unitrow_read h ee x
  rcases r.2.2 with z|⟨_,_,i,_,_,ix⟩
  · have silent := (reread_blank sym (unitrow_orbit h) e e x a ee r).mp z
    exact .inr (fun i ki => silent i
      (local_incidence ((p.1.2.2 hit i).mpr (local_incidence ki))))
  exact .inl ⟨i,sym _ _ ix⟩

theorem unitrow_cases (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) (hit : Q y t) (x : X) :
    Origin Q x ∨ ∃ i, Q x i := by
  obtain ⟨_,_,_,ee,_,fi,off⟩ := unitrow_cover h.2 hit
  rcases unitrow_visible h ee x with live|left
  · exact .inr live
  rcases unitrow_visible h fi x with live|right
  · exact .inr live
  exact .inl (unitrow_zero h.2 ee fi off left right)

/-- Move a single detected cell to any unit. -/
theorem unitrow_move (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) (ee : Q e e)
    (p : Contact.Paired Q H G) (xi : H x i) (iy : Q i y) :
    ∃ a, RawRead Q e x y a := by
  have sym := unitrow_symmetry h
  obtain ⟨j,ej⟩ := p.1.1 e
  obtain ⟨d,ed⟩ := p.2.1.1 e
  have comp := raw_chain (unitrow_contact h ee iy)
    (raw_flip (unitrow_contact h ee ((p.2.2 ej ed).mp ee)))
  have m := raw_transpose sym (raw_second (raw_transpose sym comp)
    (sc_swap sym (repeat_paired.mp p)) xi ej)
  exact ⟨d,(p.2.1.2.2 ed e).mp (.inl am_refl),m,.inr ⟨_,_,i,p,xi,iy⟩⟩

/-- Totality at every cell follows from the unit rows. -/
theorem unitrow_total (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) (ee : Q e e) :
    ∀ x y, ∃ a, RawRead Q e x y a := by
  have sym := unitrow_symmetry h
  intro x y
  rcases unitrow_cases h ee x with z|⟨t,xt⟩
  · have m := (reread_null (a:=y) (e:=x) sym z z).2.1
    exact ⟨x,.inr (fun ⟨i,_,xi⟩ => z i xi),raw_chain (raw_transpose sym m)
      (reread_null (a:=x) (e:=e) sym z z).2.1,.inl z⟩
  obtain ⟨k,_,_,kk,kx,_⟩ := unitrow_cover h.2 xt
  obtain ⟨_,_,p,kx'⟩ := unitrow_reach h.1 kk xt kx
  obtain ⟨z,zy⟩ := p.2.1.2.1 y
  obtain ⟨a,r⟩ := unitrow_read h kk z
  have read := table_transfer r (raw_chain (raw_flip (unitrow_invariant h kk p kx' zy)) r.2.1)
  rcases read.2.2 with blank|⟨_,_,_,q,xi,iy⟩
  · exact ⟨a,(reread_null (e:=e) (a:=e) sym blank blank).1,
      raw_chain read.2.1 (reread_null (a:=k) (e:=e) sym blank blank).2.1,.inl blank⟩
  exact unitrow_move h ee q xi iy

#print axioms unitrow_visible
#print axioms unitrow_cases
#print axioms unitrow_move
#print axioms unitrow_total
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
