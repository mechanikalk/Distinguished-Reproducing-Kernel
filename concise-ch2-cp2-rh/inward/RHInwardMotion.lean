import RHInwardEvery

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

/-- A forward change agrees with the paths from its image of e.
    Compose with the inverse of an already recovered comparison at
    that image and propagate the fixed row. -/
theorem inward_align (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (axis : ∀ x, Contact.A Q e x → PathAxis Q e x) (h : Transmits Q H G)
    (ea : H e a) (xy : H x y) : ContactPath Q e a x y := by
  obtain ⟨b,eb⟩ := h.2.1 e
  obtain ⟨A,B,r,hit⟩ := (incidence_reach axis
    ((h.2.2.1 ea).1 e (.inl (fun _ => Iff.rfl)))).resolve_left
    (fun z => z b (h.2.2.2.2 ea eb loop))
  have p := repeat_paired.mp r
  have back := repeat_paired.mpr (rb_shift_back p)
  have swap := sc_swap sym (rb_shift_back p)
  have q : Transmits Q (fun u v => A v u) (fun u v => B v u) :=
    ⟨back.1.1,back.2.1.1,fun k => ⟨fun i => (back.1.2.2 k i).mp,(sc_origin (rb_shift_back p) k).mp⟩,
      fun k => ⟨fun i => (back.2.1.2.2 k i).mp,(sc_origin swap k).mp⟩,fun k l => (back.2.2 k l).mp⟩
  have routes := incidence_routes loop axis
  obtain ⟨z,zy⟩ := r.1.2.1 y
  have xz := inward_fixed sym (b:=e) (fun t => ⟨t,routes t⟩) (inward_chain h q)
    (e:=e) (a:=e) ⟨a,ea,hit⟩ (fun _ => Iff.rfl) (x:=x) (u:=z) ⟨y,xy,zy⟩
  obtain ⟨i,xi⟩ := r.1.1 x
  exact inward_name (incidence_lift r hit xi (routes x)) (rw_pair_congr p xi zy xz)

/-- Complete the outputs by all names for the same row.
    Every output of the completed comparison is forced. -/
theorem inward_graph (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (axis : ∀ x, Contact.A Q e x → PathAxis Q e x) (h : Transmits Q H G)
    (ea : H e a) :
    ContactPath Q e a x y ↔ ∃ u, H x u ∧ Contact.Row Q u y := by
  constructor
  · intro path
    obtain ⟨u,xu⟩ := h.1 x
    have ref := inward_align sym loop axis h ea ea
    obtain ⟨_,r⟩ := incidence_extend sym loop axis ref
    exact ⟨u,xu,incidence_unique sym (incidence_return.mp r) ref
      (inward_align sym loop axis h ea xu) path⟩
  rintro ⟨u,xu,same⟩
  exact inward_name (inward_align sym loop axis h ea xu) same

/-- The input relations may omit names, have no specified inverse
    and test only positive contacts. On rows they already give a
    reversible exact comparison. -/
theorem inward_complete (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (reach : ∀ x, Contact.A Q e x → ReachesUnit Q e x)
    (h : Transmits Q H G) (ea : H e a) (eb : G e b) :
    PathReturn Q e a b ∧
    (∀ x y, ContactPath Q e a x y ↔ ∃ u, H x u ∧ Contact.Row Q u y) ∧
    (∀ x y, ContactPath Q e b x y ↔ ∃ u, G x u ∧ Contact.Row Q u y) ∧
    (∀ x y u v, H x u → G y v → (Q x y ↔ Q u v)) := by
  have axis := (inward_axis sym loop).mp reach
  have g : Transmits Q G H := ⟨h.2.1,h.1,h.2.2.2.1,h.2.2.1,
    fun k l r => sym _ _ (h.2.2.2.2 l k (sym _ _ r))⟩
  have first (x y : X) := inward_graph (x:=x) (y:=y) sym loop axis h ea
  have second (x y : X) := inward_graph (x:=x) (y:=y) sym loop axis g eb
  have r : PathReturn Q e a b := by
    apply (inward_every sym loop reach).mp
    constructor
    · intro x
      obtain ⟨u,xu⟩ := h.1 x
      obtain ⟨v,xv⟩ := g.1 x
      exact ⟨u,v,inward_align sym loop axis h ea xu,inward_align sym loop axis g eb xv⟩
    intro x y u v xu yv hit
    obtain ⟨i,xi,iu⟩ := (first x u).mp xu
    obtain ⟨j,yj,jv⟩ := (second y v).mp yv
    exact (rw_column sym jv).mp ((iu j).mp (h.2.2.2.2 xi yj hit))
  exact ⟨r,first,second,fun _ _ _ _ xu yv => r.2.2 _ _ _ _
    (inward_align sym loop axis h ea xu) (inward_align sym loop axis g eb yv)⟩

#print axioms inward_align
#print axioms inward_graph
#print axioms inward_complete
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
