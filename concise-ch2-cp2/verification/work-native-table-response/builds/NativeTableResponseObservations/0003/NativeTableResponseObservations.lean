import NativeTableResponseUncalibrated
import NativeTableResponseSame
import NativeTableResponseChange
import NativeTableResponseFirstMotions

/-! Define which comparisons are kept when testing the need for calibration. In the accepted class they fix the table even if the marks were chosen independently. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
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
variable {e f g i j k x y z w o a b c d r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

structure SameObservations (K J : X → X → X → Prop) : Prop where
  incidence : Equivalent (KernelEdges K) (KernelEdges J)
  labels : ∀ x z, ConstantRow K x z ↔ ConstantRow J x z
  pole : Pole K ↔ Pole J
  edges : Equivalent (TableEdges K) (TableEdges J)
  transports : ∀ S, Transport K S ↔ Transport J S
  actions : ∀ S, TableAction K S ↔ TableAction J S
  quadrance : Agree (ReadQ K) (ReadQ J)
  spread : Agree (ReadS K) (ReadS J)

theorem observations (t : Equivalent (KernelEdges K) (KernelEdges L))
    (u : ∀ x z, ConstantRow K x z ↔ ConstantRow L x z)
    (m : ∀ S, Transport K S ↔ Transport L S)
    (g : ∀ S, TableAction K S ↔ TableAction L S) : SameObservations K L :=
  ⟨t,u,pole_change t u,edges_change t u,m,g,(read_change t u).1,(read_change t u).2⟩

theorem PencilData.constant (h : PencilData K e f o) :
    ConstantRow K x z ↔ Origin (KernelEdges K) x ∧ z=e := by
  have p := h.spine
  constructor
  · intro g
    have ez := (read_unit p h.anchor h.comm true h.agree z).mp ⟨_,g⟩
    refine ⟨?_,ez⟩
    intro y hit
    obtain ⟨w,_,k,row⟩ := hit
    obtain ⟨_,_,_,unique⟩ := dual_value p h.anchor h.comm true x y
    have eq := ((unique _ ((h.agree x y _).mp k)).trans
      (unique _ ((h.agree x y _).mp (g y))).symm).trans ez
    have ro : ConstantRow K w e :=
      (read_unit p h.anchor h.comm true h.agree _).mp ⟨_,row⟩ ▸ row
    have re : ConstantRow K e e := eq ▸ ro
    exact h.normalized.diagonal e ⟨_,_,re e,re⟩
  · rintro ⟨u,rfl⟩
    exact (p.pin u).symm ▸ (free_response.mp (free_iff.mpr h)).2.origin_row p

theorem PencilData.unique (h : PencilData K e f o) (b : PencilData L g i j)
    (same : SameObservations K L) : e=g ∧ o=j ∧ Agree K L := by
  have origin := b.spine.pin ((same.incidence.origin _).mp h.spine.origin)
  have unit := (b.constant.mp ((same.labels o e).mp (h.constant.mpr ⟨h.spine.origin,rfl⟩))).2
  subst g
  exact ⟨rfl,origin,fun x y z =>
    (h.agree x y z).trans ((same.incidence.dual e true x y z).trans (b.agree x y z).symm)⟩

theorem PencilData.change (h : PencilData K e f o) (s : SameObservations K L) :
    Site (KernelEdges L) e f o L :=
  (site_change s.incidence s.transports).mp ((pencil_data_iff.mp h).1)

#print axioms SameObservations
#print axioms observations
#print axioms PencilData.constant
#print axioms PencilData.unique
#print axioms PencilData.change
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
