import BSgFresh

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- For each challenger in the span, find two marked points in its
    own span at the same pole threshold. Test the second point against
    the span enlarged by the first. All insertions use the same G. -/
def BSgMeet (Q : X → X → Prop) (e o A B n t : X) (C : X → Prop)
    (G : X → X → Prop) (x c : X) : Prop :=
  BSgFresh Q e o A B C G x c ∧
  ∀ y b, BUSpan Q e o A B C x y → BUPoint Q e o A B y b →
    BSgFresh Q e o A B C G y b →
    ∃ u v z a, BUSpan Q e o A B C y u ∧ BUSpan Q e o A B C y z ∧
      BPoAt Q e o n t u ∧ BPoAt Q e o n t z ∧
      BUPoint Q e o A B u v ∧ BUPoint Q e o A B z a ∧
      BSgFresh Q e o A B C G u v ∧
      BSgFresh Q e o A B (BUSpan Q e o A B C u) G z a

theorem bsg_meet (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) j G)
    (nj : ¬ SameRow Q j o) (reach : BInReach Q e o A B n t)
    (chain : BUChain Q e o A B i C) (pt : BUPoint Q e o A B x b) :
    BUFree Q e o A B C x ↔ BSgMeet Q e o A B n t C G x b := by
  have old := (bu_closed w chain).2
  have fresh := fun {u v} (pu : BUPoint Q e o A B u v) =>
    bsg_fresh w hA hB mask nh path nj reach chain pu
  constructor
  · intro free
    refine ⟨(fresh pt).mpr free.1,?_⟩
    intro y c xy py new
    have split := ((bmo_after w reach old ⟨b,pt⟩).mp free).2 _
      (bu_span w old ⟨c,py⟩) ⟨fun _ => bu_old,y,bu_seed,(fresh py).mp new⟩
      (fun _ => bu_nested xy) t reach
    obtain ⟨I,closed,ci,ih,⟨_,u,⟨iu,⟨v,pu⟩,tu⟩,cu⟩,_,z,⟨yz,⟨a,pz⟩,tz⟩,iz⟩ := split
    have miss : ¬ C u := fun hit => cu ⟨hit,⟨v,pu⟩,tu⟩
    have fu := bu_replace free (bu_nested xy (ih u iu)) miss
    obtain ⟨k,ik⟩ := (an_group w).reversible.toProbeSum.total i e
    have next := bu_more chain ik ⟨v,pu⟩ fu
    exact ⟨u,v,z,a,ih u iu,yz,tu,tz,pu,pz,(fresh pu).mpr miss,
      (bsg_fresh w hA hB mask nh path nj reach next pz).mpr
        (fun uz => iz ⟨uz I closed ci iu,⟨a,pz⟩,tz⟩)⟩
  rintro ⟨step,all⟩
  refine ⟨(fresh pt).mp step,?_⟩
  intro y xy miss
  obtain ⟨c,py⟩ := (bu_span w old ⟨b,pt⟩).1 y xy
  obtain ⟨u,v,z,a,yu,yz,_,_,pu,pz,new,more⟩ := all y c xy py ((fresh py).mpr miss)
  exact ⟨u,yu,(fresh pu).mp new,fun uy => bsg_outside w pz more (bu_nested uy yz)⟩

#print axioms BSgMeet
#print axioms bsg_meet
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
