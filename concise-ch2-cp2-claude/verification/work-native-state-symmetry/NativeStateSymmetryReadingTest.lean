import NativeStateSymmetryStart

/-! Check a reading against incidence and motion recovered from that same reading. The raw test does not take a scalar structure, a prior table or a channel tag. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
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

def ReadsBack (A : X → X → X → Prop) :=
  let Q := Flow.Contact A
  ∃ e f o, Flow.UnitMark A e ∧ Start Q e f o ∧ Projected (Mask Q e o) e f o A

theorem Start.metric (h : Start Q e f o) (x y q t : X) :
    Ratios (Mask Q e o) e f o x y q t ↔ Projective.metric Q e true x y q t :=
  (Responds.metric (start_iff.mp h) x y q t).trans
    (((start_iff.mp h).mask.metric e true x y q t).symm)

theorem Start.projects (h : Start Q e f o) :
    Projected (Mask Q e o) e f o A ↔ Flow.Channel Q e A := by
  have u (x y q : X) := exists_congr fun t => h.metric x y q t
  have v (x y t : X) := exists_congr fun q => h.metric x y q t
  constructor
  · exact fun c => c.imp (fun a x y z => (a x y z).trans (u x y z))
      (fun a x y z => (a x y z).trans (v x y z))
  exact fun c => c.imp (fun a x y z => (a x y z).trans (u x y z).symm)
    (fun a x y z => (a x y z).trans (v x y z).symm)

theorem Start.under (h : Start Q e f o) (b : Equivalent Q P) : Start P e f o := by
  have r := (start_iff.mp h).realizes
  have a : RealizesTable P e f o (Build Q e f o) :=
    ⟨r.1,fun x y => (b x y).symm.trans (r.2 x y)⟩
  exact start_iff.mpr a.presents

theorem relabel_reading (v : Flow.Channel Q e A) (b : Equivalent Q P) : Flow.Channel P e A :=
  v.imp (fun t x y z => (t x y z).trans (exists_congr fun w => b.metric e true x y z w))
    (fun t x y z => (t x y z).trans (exists_congr fun w => b.metric e true x y w z))

theorem reads_back_iff : ReadsBack A ↔ ∃ Q e, Pointed Q e ∧ Flow.Channel Q e A := by
  constructor
  · rintro ⟨e,f,o,_,s,t⟩
    exact ⟨_,e,⟨f,o,start_iff.mp s⟩,s.projects.mp t⟩
  rintro ⟨Q,e,h,v⟩
  obtain ⟨g,u⟩ := channel_unit h v
  obtain ⟨f,o,d⟩ := h
  have s := (start_iff.mpr d).under g
  exact ⟨e,f,o,(u e).mpr rfl,s,s.projects.mpr (relabel_reading v g)⟩

#print axioms ReadsBack
#print axioms Start.metric
#print axioms Start.projects
#print axioms Start.under
#print axioms relabel_reading
#print axioms reads_back_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
