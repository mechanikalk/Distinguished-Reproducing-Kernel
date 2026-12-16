import NativeTableResponseFirst
import NativeTableResponseSelection

/-! The first power satisfies the uncalibrated requirements on its own incidence. Changing the marks cannot turn it into an accepted table. -/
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

def Uncalibrated (K : X → X → X → Prop) (e f o : X) :=
  let Q := KernelEdges K
  LocalSpine Q e f o ∧ PreservesProbes Q K ∧ Responds Q e K ∧ ∃ t, K e e t

theorem FreeData.uncalibrated (h : FreeData K e f o) : Uncalibrated K e f o :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩

theorem first_uncalibrated (p : Spine Q e f o) (a : Anchor Q e) (c : Abelian Q e f) :
    let J := Projective.form Q e true
    Uncalibrated J e f o ∧ ¬ FreeData J e f o := by
  let J := Projective.form Q e true
  have g := first_edges p a
  have r := spine_under g p
  have b : Anchor (KernelEdges J) e := by
    obtain ⟨_,_,ho,rw,sub,hit⟩ := a
    exact ⟨_,_,(g.origin _).mp ho,(g.radial _ _).mp rw,(g.sum _ _ _).mp sub,(g _ _).mp hit⟩
  have j := (central_iff p).mpr c
  have u : Abelian (KernelEdges J) e f := (central_iff r).mp
    (fun _ _ m n => j _ _ (parallel_under g.reverse m) (parallel_under g.reverse n))
  have val := g.form e true
  have resp := (choice_sync r u).mpr (first_sync r b)
  obtain ⟨_,_,v,_⟩ := form_value p true e e
  refine ⟨⟨r.local_spine,?_,?_,_,v⟩,?_⟩
  · intro x y l k same z
    exact (val x y z).trans ((first_probes r x y l k same z).trans (val l k z).symm)
  · intro D E x y k d w s h ry eq z
    exact (val x y z).trans ((resp D E x y k d w s h ry eq z).trans
      (exists_congr fun t => and_congr (val e e t).symm Iff.rfl))
  · intro h
    obtain ⟨⟨t,k⟩,resp⟩ := h.2.2.2
    exact first_not_sample r b ⟨⟨_,(val e e t).mp k⟩,fun z l => resp z ((val e e z).mpr l)⟩

theorem first_not_data (p : Spine Q e f o) (a : Anchor Q e)
    (g i j : X) : ¬ PencilData (Projective.form Q e true) g i j := by
  intro d
  have t := read_unit d.spine d.anchor d.comm true d.agree
  obtain rfl := (t e).mp ⟨o,(first_constant p).mpr ⟨p.origin,rfl⟩⟩
  have eq := first_edges p a
  have k : Agree (Projective.form Q e true) (Dual Q e true) :=
    fun x y z => (d.agree x y z).trans (eq.dual e true x y z).symm
  obtain ⟨_,_,_,two,sq,cu⟩ := diagonal_exists p
  have mul := p.incidence.projective_times p.moves
  apply first_not_sample p a
  apply (sample_iff p two sq cu).mpr
  have base := p.unit_form two
  have same := (k _ _ _).mpr ⟨_,base,_,(mul _ _ _).mpr sq,(mul _ _ _).mpr cu⟩
  obtain ⟨_,_,_,uniq⟩ := form_value p true _ _
  exact fun _ => ⟨fun h => (uniq _ h).trans (uniq _ same).symm,fun h => h.symm ▸ same⟩

#print axioms Uncalibrated
#print axioms FreeData.uncalibrated
#print axioms first_uncalibrated
#print axioms first_not_data
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
