import BMoMeetLayer

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f A B n t s j x : X} {C H : X → Prop}

/-- Both strict inclusions must be witnessed at the same threshold
    and with the same intermediate closed family. -/
def BMoSplit (Q : X → X → Prop) (e o A B n t : X) (C H : X → Prop) : Prop :=
  ∃ I, BUClosed Q e o A B I ∧ (∀ a, C a → I a) ∧ (∀ a, I a → H a) ∧
    BUProper (BMoPart Q e o A B n t C) (BMoPart Q e o A B n t I) ∧
    BUProper (BMoPart Q e o A B n t I) (BMoPart Q e o A B n t H)

theorem bmo_split_interval (split : BMoSplit Q e o A B n t C H) :
    ∃ I, BUClosed Q e o A B I ∧ BUProper C I ∧ BUProper I H := by
  obtain ⟨I,closed,ci,ih,⟨_,u,iu,cu⟩,_,z,hz,iz⟩ := split
  exact ⟨I,closed,⟨ci,u,iu.1,fun c => cu ⟨c,iu.2⟩⟩,ih,z,hz.1,fun i => iz ⟨i,hz.2⟩⟩

/-- Test every actual enlargement H, including those for which no
    pole outside C has yet been supplied. Pick the threshold after H. -/
theorem bmo_after (w : rw_marked Q e o f M D P)
    (reach : BInReach Q e o A B n t) (old : BUClosed Q e o A B C)
    (pt : BULive Q e o A B x) :
    BUFree Q e o A B C x ↔ ¬ C x ∧ ∀ H, BUClosed Q e o A B H → BUProper C H →
      (∀ a, H a → BUSpan Q e o A B C x a) →
      ∀ q, BInReach Q e o A B n q → BMoSplit Q e o A B n q C H := by
  constructor
  · intro free
    refine ⟨free.1,?_⟩
    rintro H closed ⟨inc,y,hy,cy⟩ sub q atQ
    have fy := bu_replace free (sub y hy) cy
    obtain ⟨z,pz,yz,fz⟩ := atQ.2 C y old (closed.1 y hy) fy
    have hz := yz H closed inc hy
    obtain ⟨v,zv,cv,no⟩ := fz.2 z bu_seed fz.1
    have hv := zv H closed inc hz
    obtain ⟨u,pu,vu,fu⟩ := atQ.2 C v old (closed.1 v hv) (bu_replace fz zv cv)
    have hu := vu H closed inc hv
    have inside : ∀ a, BUSpan Q e o A B C u a → H a :=
      fun _ ua => ua H closed inc hu
    refine ⟨_,bu_span w old pu.1,fun _ => bu_old,inside,?_,?_⟩
    · exact ⟨fun _ p => ⟨bu_old p.1,p.2⟩,u,⟨bu_seed,pu⟩,fun p => fu.1 p.1⟩
    exact ⟨fun a p => ⟨inside a p.1,p.2⟩,z,⟨hz,pz⟩,fun p => no (bu_nested vu p.1)⟩
  rintro ⟨cx,all⟩
  refine (bu_interval w old pt).mpr ⟨⟨fun _ => bu_old,x,bu_seed,cx⟩,?_⟩
  exact fun H closed proper sub => bmo_split_interval (all H closed proper sub t reach)

/-- Keep the threshold fixed for the initial strict inclusion and
    for both sides of every intermediate comparison. -/
def BMoMeet (Q : X → X → Prop) (e o A B n t : X) (C E : X → Prop) : Prop :=
  BUProper (BMoPart Q e o A B n t C) (BMoPart Q e o A B n t E) ∧
  ∀ H, BUClosed Q e o A B H → BUProper C H → (∀ a, H a → E a) →
    BMoSplit Q e o A B n t C H

theorem bmo_free (w : rw_marked Q e o f M D P)
    (reach : BInReach Q e o A B n t) (old : BUClosed Q e o A B C)
    (pt : BULive Q e o A B x) :
    BUFree Q e o A B C x ↔ BMoMeet Q e o A B n t C (BUSpan Q e o A B C x) := by
  constructor
  · intro free
    obtain ⟨z,pz,xz,fz⟩ := reach.2 C x old pt free
    exact ⟨⟨fun _ p => ⟨bu_old p.1,p.2⟩,z,⟨xz,pz⟩,fun p => fz.1 p.1⟩,
      fun H closed proper sub => ((bmo_after w reach old pt).mp free).2 H closed proper sub t reach⟩
  rintro ⟨⟨_,z,hit,miss⟩,all⟩
  exact (bu_interval w old pt).mpr
    ⟨⟨fun _ => bu_old,z,hit.1,fun cz => miss ⟨cz,hit.2⟩⟩,
      fun H closed proper sub => bmo_split_interval (all H closed proper sub)⟩

theorem bmo_rank (w : rw_marked Q e o f M D P)
    (reach : BInReach Q e o A B n t)
    (hs : rc_count Q e o s) (sj : IntrinsicSum Q s e j) :
    BUIndependent Q e o A B j ↔ ∃ C x, BUChain Q e o A B s C ∧
      BULive Q e o A B x ∧ BMoMeet Q e o A B n t C (BUSpan Q e o A B C x) := by
  constructor
  · intro yes
    obtain ⟨C,x,chain,pt,interval⟩ := (bu_advance w hs sj).mp yes
    have old := (bu_closed w chain).2
    exact ⟨C,x,chain,pt,(bmo_free w reach old pt).mp ((bu_interval w old pt).mpr interval)⟩
  rintro ⟨C,x,chain,pt,meet⟩
  exact ⟨_,bu_more chain sj pt ((bmo_free w reach (bu_closed w chain).2 pt).mpr meet)⟩

#print axioms BMoSplit
#print axioms bmo_split_interval
#print axioms bmo_after
#print axioms BMoMeet
#print axioms bmo_free
#print axioms bmo_rank
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
