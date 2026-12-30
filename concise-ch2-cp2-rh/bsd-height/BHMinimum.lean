import BHReach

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
variable {K L : X → X → X → Prop}


variable {g h A B C D' E F G H J N R S T U V W Y Z : X}

variable {S₀ : X → X → Prop}

theorem bh_closed {J₀ : X → X → Prop}
    (law : BJRule Q e o n c J₀) : BHClosed Q e o n c J₀ :=
  fun _ _ _ _ _ _ pa pb pc line ha hb =>
    (law _ _ _ _ _ _ pa pb pc line).mpr ⟨fun _ => hb,fun _ => ha⟩

/-- For every choice of a single point a closed family contains
    it while excluding one of the proposed two generators. -/
theorem bh_minimum
    (all : BFExact Q e o K L i p n q c W j k a)
    (trace : BJRule Q e o n c (fun x _ => BJTrace Q e o K L i p x))
    (even : BJRule Q e o n c (BFEven Q e o n c W))
    (anchor : BJPoint Q e o c W o) (npt : BJPoint Q e o c n j)
    (pt : BJPoint Q e o c x U) :
    ∃ S, BHClosed Q e o n c S ∧ S x U ∧ (¬ S W o ∨ ¬ S n j) := by
  obtain ⟨_,_,_,_,_,_,tr,bad,_,_,_,_,ng,yes,no,_⟩ := all.2.2.1
  have hit := (bj_trace all npt ng).mpr yes
  rcases (bj_bits all pt).1 with ok|nt
  · exact ⟨_,bh_closed trace,ok,.inl (fun h => bad ((bj_trace all anchor tr).mp h))⟩
  rcases (bj_bits all pt).2.1 with ok|ne
  · exact ⟨_,bh_closed even,ok,.inr no⟩
  refine ⟨fun y V => BJTrace Q e o K L i p y ↔ BFEven Q e o n c W y V,
    ?_,⟨fun h => (nt h).elim,fun h => (ne h).elim⟩,.inr (fun h => no (h.mp hit))⟩
  intro r A s B z Z pa pb pc line ra sb
  exact (trace r A s B z Z pa pb pc line).trans
    (Iff.trans ⟨fun h => ra.symm.trans (h.trans sb),fun h => ra.trans (h.trans sb.symm)⟩
      (even r A s B z Z pa pb pc line).symm)

#print axioms bh_closed
#print axioms bh_minimum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
