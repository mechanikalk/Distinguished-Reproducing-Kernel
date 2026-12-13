import NativeFactorsPass

/-! All inhabited fixed tables are exactly the compact solutions. On a generated table one row with only one allowed label suffices. -/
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
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

theorem Reconstructs.admits_lift (h : Reconstructs Q e f o K) : AdmitsLift K e f o := by
  obtain ⟨s,v⟩ := direct_dual.mp h
  have r := symmetry_test.mpr (transpose_model.mpr (h.under h.both.1))
  exact ⟨(bound_row s.1.spine s.from_contact v e o).mpr ⟨rfl,rfl⟩,factor_geometry r.1.start⟩

theorem Reconstructs.regrow (h : Reconstructs Q e f o K) : Agree K (Regrow K) := by
  obtain ⟨s,v⟩ := direct_dual.mp h
  have r := (symmetry_test.mpr (transpose_model.mpr (h.under h.both.1))).model
  obtain ⟨a,l⟩ := direct_dual.mp r
  intro x y z
  refine ⟨fun t => ⟨_,_,_,h.admits_lift,(lift_dual a _ _ _).mpr ((l _ _ _).mp t)⟩,?_⟩
  rintro ⟨b,i,j,g,t⟩
  obtain ⟨hj,hb⟩ := (bound_row s.1.spine s.from_contact v b j).mp g.1
  subst j b
  have start : Start (Touches K o) e i o :=
    ⟨weak_sketch_iff.mpr g.2.spine,a.2⟩
  exact (l _ _ _).mpr ((lift_dual start _ _ _).mp t)

theorem regrow_solution :
    LiveReading K ∧ Agree K (Regrow K) ↔ ∃ e f o, Datum K e f o := by
  constructor
  · rintro ⟨⟨x,y,z,k⟩,g⟩
    obtain ⟨a,i,j,h,_⟩ := (g x y z).mp k
    have m : RowBound (Regrow K) a j := fun _ _ t => h.1 _ _ ((g _ _ _).mpr t)
    have r := (AdmitsLift.completed h m).replace g
    exact ⟨_,_,_,self_consistent.mp (r.under r.both.1)⟩
  rintro ⟨_,_,_,k⟩
  have h := self_consistent.mpr k
  exact ⟨(Reconstructs.admits_lift h).live,Reconstructs.regrow h⟩

theorem on_regrow (l : LiveReading (Regrow K)) (m : RowBound (Regrow K) e o) :
    ∃ f, Datum (Regrow K) e f o := by
  obtain ⟨_,i,_,g⟩ := regrow_live.mp l
  obtain ⟨_,rfl,rfl⟩ := g.pinned m
  have r := g.completed m
  exact ⟨i,self_consistent.mp (r.under r.both.1)⟩

#print axioms Reconstructs.admits_lift
#print axioms Reconstructs.regrow
#print axioms regrow_solution
#print axioms on_regrow
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
