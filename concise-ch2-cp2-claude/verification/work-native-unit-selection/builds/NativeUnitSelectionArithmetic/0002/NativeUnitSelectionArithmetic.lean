import NativeUnitSelectionResidue

/-! The marked information required by the projective decoder is visible in every compatible table. All-incidence symmetry cannot supply that unique nonzero mark. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection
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

def UnitRow (K : X → X → X → Prop) (e : X) := ∃ o, ConstantRow K o e

theorem visible_unit (h : Fits K) :
    ∃ e, Pointed (KernelEdges K) e ∧ (∀ z, UnitRow K z ↔ z=e) ∧
      (∀ D, Bridge (KernelEdges K) (KernelEdges K) D →
        (Reindexes K D → Fixes D e) ∧ (Reindexes (Residue K) D ↔ Fixes D e)) ∧
      (∃ D, Bridge (KernelEdges K) (KernelEdges K) D ∧
        ¬ Reindexes K D ∧ ¬ Reindexes (Residue K) D) ∧
      ¬ Invariant (KernelEdges K) (UnitRow K) := by
  obtain ⟨e,o,p,r,u⟩ := fixes_compatible h
  have t : ∀ z, UnitRow K z ↔ z=e :=
    fun z => ⟨fun ⟨_,k⟩ => ((r _ _).mp k).2,fun v => ⟨o,(r _ _).mpr ⟨rfl,v⟩⟩⟩
  obtain ⟨D,x,g,v,n⟩ := moves_unit p
  exact ⟨e,p,t,u,⟨D,g,fun a => n ((u D g).1 a _ v),
    fun a => n ((u D g).2.mp a _ v)⟩,fun a => n ((t x).mp (a _ g _ _ v ((t e).mpr rfl)))⟩

theorem row_bootstrap (h : Fits K) (r : UnitRow K e)
    (a : Agree A (Projective.quadrance (KernelEdges K) e true) ∨
      Agree A (Projective.spread (KernelEdges K) e true)) :
    let L := RestoreLabels K
    Agree L (Reconstitute A) ∧
    (∀ x y q t, Flow.Rebuild A x y q t ↔ Projective.metric (KernelEdges K) e true x y q t) ∧
    ∃ f o, Datum L e f o ∧ Calculates L e f o A ∧ Calculates (Residue L) e f o A := by
  intro L
  obtain ⟨⟨b,f,o,m⟩,s,g⟩ := h.restore
  have d := fixed_datum.mp m
  obtain ⟨x,v⟩ := r
  obtain ⟨_,rfl⟩ := (contains_row d s g x e).mp v
  have j : RealizesTable (KernelEdges K) e f o L := ⟨d,g.reverse⟩
  obtain ⟨q,t⟩ := j.readings
  have w : Reading L A := a.imp (fun c x y z => (c x y z).trans (q x y z).symm)
    (fun c x y z => (c x y z).trans (t x y z).symm)
  have u := subtable_decode d (L:=L) (fun _ _ _ => id) (fun _ _ => Iff.rfl) w
  exact ⟨u.1,(j.presents.bootstrap a).2.2.2,_,_,d,u.2.1,u.2.2.1⟩

#print axioms UnitRow
#print axioms visible_unit
#print axioms row_bootstrap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection
