import RHEchoLive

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

/-- Run the inverse composite at the image i, which need only have
    a contact. Neither a preimage of e nor a diagonal is supplied. -/
theorem echo_pair (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (et : Q e t) (h : KeepsShared Q e a) :
    Contact.Paired Q (ContactPath Q e a) (SharedColumn Q e a) := by
  have m := shared_send sym h
  obtain ⟨i,ei⟩ := h.1 e
  obtain ⟨s,_,is',_⟩ := h.2 e e t i i et et ei ei
  have ex := (ei.1 e).mp (.inl (fun _ => Iff.rfl))
  obtain ⟨j,q,ij,je⟩ := echo_path sym p et ex is'
  have n := inward_chain (shared_send sym q) (shared_send sym q)
  have back := echo_fixed sym p et (inward_chain m n) ⟨i,ei,j,ij,je⟩
  have forth := echo_fixed sym p is' (inward_chain n m) ⟨e,⟨j,ij,je⟩,ei⟩
  refine ⟨⟨m.1,?_,fun r => r.1⟩,⟨m.2.1,?_,?_⟩,?_⟩
  · intro x
    obtain ⟨r,xr⟩ := n.1 x
    obtain ⟨s,rs⟩ := m.1 r
    exact ⟨r,inward_name rs (fun t => (forth.1 ⟨r,xr,rs⟩ t).symm)⟩
  · intro x
    obtain ⟨r,xr⟩ := n.2.1 x
    obtain ⟨s,rs⟩ := m.2.1 r
    exact ⟨r,shared_name sym rs (fun t => (forth.2 ⟨r,xr,rs⟩ t).symm)⟩
  · intro x y xy k
    refine ⟨xy.1 k,?_⟩
    intro ky
    obtain ⟨z,yz⟩ := n.2.1 y
    have kz := (n.2.2.2.1 yz).1 k ky
    exact frame_direction.mpr (am_along (frame_direction.mp kz)
      (am_rev (back.2 ⟨y,xy,yz⟩)))
  intro x y r s xr ys
  refine ⟨m.2.2.2.2 xr ys,?_⟩
  intro rs
  obtain ⟨u,ru⟩ := n.1 r
  obtain ⟨v,sv⟩ := n.2.1 s
  have xv := (back.1 ⟨r,xr,ru⟩ v).mpr (n.2.2.2.2 ru sv rs)
  exact sym _ _ ((back.2 ⟨s,ys,sv⟩ x).mpr (sym _ _ xv))

/-- A live direction consists exactly of the blanks and the points
    obtainable by two applications of the same comparison. -/
theorem echo_orbit (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (et : Q e t) (x : X) :
    Contact.A Q e x ↔ Origin Q x ∨
    ∃ H G i, sc_pair Q H G ∧ H e i ∧ H i x := by
  constructor
  · intro ex
    rcases echo_cases sym p et x with z|⟨s,xs⟩
    · exact .inl z
    obtain ⟨a,h,xa,ae⟩ := echo_path sym p et ex xs
    obtain ⟨b,ab⟩ := h.1 a
    rcases ab.2 with ⟨z,_⟩|⟨_,_,⟨_,j,_,aj,_⟩,_⟩
    · exact (inward_blank ae z t et).elim
    have pair := repeat_paired.mp (echo_pair sym p aj h)
    exact .inr ⟨_,_,a,rb_shift_back pair,ae,xa⟩
  rintro (z|⟨_,_,a,q,ea,ax⟩)
  · exact .inr (fun ⟨u,_,xu⟩ => z u xu)
  exact frame_direction.mpr ((q.1.2.2 ax e).mp ((q.1.2.2 ea e).mp am_unit))

theorem echo_move (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (et : Q e t) (ex : Contact.A Q e x) (xs : Q x s) :
    ∃ H G, sc_pair Q H G ∧ H e x := by
  obtain ⟨_,_,i,q,ei,ix⟩ := ((echo_orbit sym p et x).mp ex).resolve_left (fun z => z s xs)
  exact ⟨_,_,sc_join q q,i,ei,ix⟩

#print axioms echo_pair
#print axioms echo_orbit
#print axioms echo_move
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
