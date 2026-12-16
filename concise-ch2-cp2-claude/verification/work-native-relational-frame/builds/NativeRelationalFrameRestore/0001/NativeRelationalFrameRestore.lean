import NativeRelationalFramePresentation

/-! Only the unit needs to accompany binary incidence. A table supplies this label via its own constant row. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def Pointed (Q : X → X → Prop) (e : X) := ∃ f o, Presents Q e f o

def RestoreTable (Q : X → X → Prop) (e x y z : X) :=
  ∀ f o, Trace (Mask Q e o) e f o → Build Q e f o x y z

def RestoreLabels (K : X → X → X → Prop) (x y z : X) :=
  ∃ a b, ConstantRow K a b ∧ RestoreTable (KernelEdges K) b x y z

variable (d : RealizesTable Q e f o K)
include d

theorem RealizesTable.dual : Agree K (Dual Q e true) :=
  fun x y z => ((datum_iff.mp d.1).2.2.2 x y z).trans (d.2.dual e true x y z).symm

theorem RealizesTable.independent (h : Trace (Mask Q e j) e i j) :
    j=o ∧ Agree K (Build Q e i j) := by
  have g := mask_returns h.origin h.unit
  have p := spine_under g.reverse h.spine
  have v := (shared_iff p).mpr d.anchor
  exact ⟨d.spine.pin p.origin,fun x y z => (d.dual x y z).trans (build_dual p v x y z).symm⟩

theorem RealizesTable.restore : Agree K (RestoreTable Q e) :=
  fun x y z => ⟨fun k _ _ h => ((d.independent h).2 x y z).mp k,
    fun t => (d.exact x y z).mpr (t f o d.presents.1)⟩

theorem RealizesTable.unique (a : RealizesTable Q e i j L) : o=j ∧ Agree K L :=
  ⟨a.spine.pin d.spine.origin,fun x y z => (d.restore x y z).trans (a.restore x y z).symm⟩

theorem RealizesTable.unit (a : RealizesTable Q g i j L) : Agree K L ↔ e=g := by
  refine ⟨fun h => ?_,?_⟩
  · exact ((datum_sound a.1).constant e (x:=o) fun y =>
      (h _ _ _).mp ((datum_sound d.1).row y)).2
  · rintro rfl
    exact (d.unique a).2

theorem RealizesTable.reread : RealizesTable Q e f o (RestoreTable Q e) := by
  have g := d.restore
  have m := datum_iff.mp d.1
  have c : Abelian Q e f := (central_iff d.spine).mp
    (central_under d.2.reverse ((central_iff m.1).mpr m.2.2.1))
  have t : Agree (RestoreTable Q e) (Dual Q e true) :=
    fun x y z => (g x y z).symm.trans (d.dual x y z)
  exact ⟨(regenerate d.spine d.anchor c t (L:=Dual Q e false) (fun _ _ _ => Iff.rfl)).1,
    fun x y => (d.2 x y).trans (g.edges x y)⟩

omit d in
theorem pointed_iff :
    Pointed Q e ↔ ∃ f o, RealizesTable Q e f o (RestoreTable Q e) :=
  ⟨fun ⟨_,_,h⟩ => ⟨_,_,h.realizes.reread⟩,fun ⟨_,_,h⟩ => ⟨_,_,h.presents⟩⟩

omit d in
theorem datum_table (h : Datum K e f o) : RealizesTable (KernelEdges K) e f o K :=
  ⟨h,fun _ _ => Iff.rfl⟩

omit d in
theorem datum_restored (h : Datum K e f o) : Agree K (RestoreLabels K) := by
  have a := datum_table h
  have m := datum_sound h
  refine fun x y z => ⟨fun k => ⟨_,_,m.row,(a.restore x y z).mp k⟩,?_⟩
  rintro ⟨_,_,r,t⟩
  obtain ⟨rfl,rfl⟩ := m.constant _ r
  exact (a.restore x y z).mpr t

#print axioms Pointed
#print axioms RestoreTable
#print axioms RestoreLabels
#print axioms RealizesTable.dual
#print axioms RealizesTable.independent
#print axioms RealizesTable.restore
#print axioms RealizesTable.unique
#print axioms RealizesTable.unit
#print axioms RealizesTable.reread
#print axioms pointed_iff
#print axioms datum_table
#print axioms datum_restored
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational
