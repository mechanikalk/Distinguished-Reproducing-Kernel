import NativeTableResponseProjection

/-! Remeasurement is a projection on candidates. Either measurement, repeated in either order, has the same result. One shared diagonal value suffices for a fixed point. -/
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

theorem Candidate.fixed (d : Candidate K e f o) (v : Agree L (Dual (KernelEdges K) e true)) :
    Agree K L ↔ PencilData K e f o := by
  constructor
  · intro g
    obtain ⟨z,k⟩ := d.1.2.2.2
    exact (d.diagonal v).mp ⟨z,k,(g e e z).mp k⟩
  · exact fun k x y z => (k.agree x y z).trans (v x y z).symm

theorem fixed_quadrance : PencilData K e f o ↔ Candidate K e f o ∧ Agree K (FromQuadrance K) :=
  ⟨fun h => ⟨h.candidate,(h.candidate.fixed h.candidate.quadrance).mpr h⟩,
    fun ⟨d,g⟩ => (d.fixed d.quadrance).mp g⟩

theorem fixed_spread : PencilData K e f o ↔ Candidate K e f o ∧ Agree K (FromSpread K) :=
  ⟨fun h => ⟨h.candidate,(h.candidate.fixed h.candidate.spread).mpr h⟩,
    fun ⟨d,g⟩ => (d.fixed d.spread).mp g⟩

theorem Candidate.repeat (d : Candidate K e f o) (v : Agree L (Dual (KernelEdges K) e true)) :
    Candidate L e f o ∧ Agree L (FromQuadrance L) ∧ Agree L (FromSpread L) := by
  have g := (d.project v).1
  exact ⟨g.candidate,(fixed_quadrance.mp g).2,(fixed_spread.mp g).2⟩

theorem Candidate.unique_fixed (d : Candidate K e f o) :
    ∃ J, Candidate J e f o ∧ Equivalent (KernelEdges K) (KernelEdges J) ∧
      Agree J (FromQuadrance J) ∧ Agree J (FromSpread J) ∧
      ∀ L g i, Candidate L e g i → Equivalent (KernelEdges K) (KernelEdges L) →
        (Agree L (FromQuadrance L) ∨ Agree L (FromSpread L)) → Agree J L := by
  obtain ⟨j,q,s⟩ := d.repeat d.quadrance
  refine ⟨_,j,(d.project d.quadrance).2.1,q,s,?_⟩
  intro L g i l h k
  exact (d.target (k.elim (fun v => fixed_quadrance.mpr ⟨l,v⟩)
    (fun v => fixed_spread.mpr ⟨l,v⟩)) h).1

theorem PencilData.unfixed (d : PencilData K e f o) :
    ∃ J, SameObservations K J ∧ Candidate J e f o ∧ ¬ Agree K J ∧
      Agree (FromQuadrance J) K ∧ Agree (FromSpread J) K ∧
      ¬ Agree J (FromQuadrance J) ∧ ¬ Agree J (FromSpread J) := by
  obtain ⟨J,s,v,_,u,diff,_,no⟩ := d.first_alternative
  have j : Candidate J e f o := by
    refine ⟨u,?_⟩
    intro x y z w a b
    obtain ⟨_,_,_,one⟩ := v x y
    exact (one z a).trans (one w b).symm
  obtain ⟨q,t⟩ := j.target d s.incidence.reverse
  exact ⟨J,s,j,diff,q,t,fun a => no e f o (fixed_quadrance.mpr ⟨j,a⟩),
    fun a => no e f o (fixed_spread.mpr ⟨j,a⟩)⟩

#print axioms Candidate.fixed
#print axioms fixed_quadrance
#print axioms fixed_spread
#print axioms Candidate.repeat
#print axioms Candidate.unique_fixed
#print axioms PencilData.unfixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
