import NativeRelationalFrameDecoder

/-! Any incidence-preserving subtable yields the same readings, regardless of which actions survive deletion. Either reading identifies the full solution on that carrier. -/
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

theorem subtable_readings (d : Datum K e f o) (s : Subtable L K)
    (g : Equivalent (KernelEdges K) (KernelEdges L)) :
    Agree (ReadQ K) (ReadQ L) ∧ Agree (ReadS K) (ReadS L) := by
  apply read_change g
  exact fun x z => ⟨fun r => (contains_row d s g x z).mpr ((identified d).2.1 x z r),
    fun r y => s _ _ _ (r y)⟩

theorem subtable_projected (d : Datum K e f o) (s : Subtable L K)
    (g : Equivalent (KernelEdges K) (KernelEdges L)) (w : Reading L A) :
    Projected K e f o A := by
  obtain ⟨q,t⟩ := subtable_readings d s g
  exact (datum_sound d).projected.mpr (w.imp
    (fun a x y z => (a x y z).trans (q x y z).symm)
    (fun a x y z => (a x y z).trans (t x y z).symm))

theorem subtable_decode (d : Datum K e f o) (s : Subtable L K)
    (g : Equivalent (KernelEdges K) (KernelEdges L)) (w : Reading L A) :
    Agree K (Reconstitute A) ∧ Calculates K e f o A ∧
    Calculates (Residue K) e f o A ∧
    (∀ x y q t, Flow.Rebuild A x y q t ↔ Ratios K e f o x y q t) := by
  have a := subtable_projected d s g w
  have t := (respond_self d).decode a
  have p := d.spine
  have c := (datum_frame d).reach
  have h := (residue_responds d).1.reach
  have u := residue_edges K
  exact ⟨fun x y z => ((fixed_datum.mpr d).2 x y z).trans (t.2.1 x y z),
    t.1,calculation_change (spine_under u p) u.reverse h c t.1,t.2.2⟩

theorem Fits.decode (h : Fits K) (w : Reading K A) :
    let L := RestoreLabels K
    Agree L (Reconstitute A) ∧ ∃ e f o, Datum L e f o ∧ Calculates L e f o A ∧
      Calculates (Residue L) e f o A ∧
      ∀ x y q t, Flow.Rebuild A x y q t ↔ Ratios L e f o x y q t := by
  obtain ⟨⟨_,_,_,d⟩,s,g⟩ := h.restore
  have t := fixed_datum.mp d
  have j := subtable_decode t s g w
  exact ⟨j.1,_,_,_,t,j.2⟩

theorem Fits.same (h : Fits K) (l : Fits L) (v : Reading K A) (w : Reading L A) :
    Agree (RestoreLabels K) (RestoreLabels L) ∧ Equivalent (KernelEdges K) (KernelEdges L) := by
  have t : Agree (RestoreLabels K) (RestoreLabels L) :=
    fun x y z => ((h.decode v).1 x y z).trans ((l.decode w).1 x y z).symm
  exact ⟨t,fun x y => (h.restore.2.2 x y).symm.trans
    ((t.edges x y).trans (l.restore.2.2 x y))⟩

#print axioms subtable_readings
#print axioms subtable_projected
#print axioms subtable_decode
#print axioms Fits.decode
#print axioms Fits.same
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational
