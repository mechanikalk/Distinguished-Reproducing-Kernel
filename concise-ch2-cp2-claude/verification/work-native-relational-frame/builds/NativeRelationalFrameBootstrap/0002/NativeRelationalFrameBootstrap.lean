import NativeRelationalFrameInterval

/-! One binary relation and a unit suffice for the two projective graphs. Each separately identifies all labels and all seven arithmetic relations. -/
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

theorem RealizesTable.readings (h : RealizesTable Q e f o K) :
    Agree (ReadQ K) (Projective.quadrance Q e true) ∧
    Agree (ReadS K) (Projective.spread Q e true) := by
  have m := datum_iff.mp h.1
  have c : Abelian Q e f := (central_iff h.spine).mp
    (central_under h.2.reverse ((central_iff m.1).mpr m.2.2.1))
  exact read_both h.spine h.anchor c true h.dual

theorem Presents.bootstrap (d : Presents Q e f o)
    (w : Agree A (Projective.quadrance Q e true) ∨ Agree A (Projective.spread Q e true)) :
    let K := Build Q e f o
    Calculates (Mask Q e o) e f o A ∧ Calculates K e f o A ∧
    Agree (RestoreTable Q e) (Reconstitute A) ∧
    (∀ x y q t, Flow.Rebuild A x y q t ↔ Projective.metric Q e true x y q t) := by
  intro K
  have h := d.realizes
  obtain ⟨q,t⟩ := h.readings
  have v : Reading K A := w.imp (fun a x y z => (a x y z).trans (q x y z).symm)
    (fun a x y z => (a x y z).trans (t x y z).symm)
  have r := (datum_sound h.1).projected.mpr v
  have a := Responds.decode d ((Responds.projected d).mpr r)
  have b := (respond_self h.1).decode r
  refine ⟨a.1,b.1,fun x y z => (h.restore x y z).symm.trans (a.2.1 x y z),?_⟩
  intro x y u l
  exact (b.2.2 x y u l).trans (((respond_self h.1).metric x y u l).trans
    ((measure_direct h.1.spine h.1.anchor true x y u l).symm.trans
      ((measure_under h.2 true).symm.trans (measure_direct h.spine h.anchor true x y u l))))

#print axioms RealizesTable.readings
#print axioms Presents.bootstrap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational
