import NativeSightForward

/-! Any proposed transverse mark in a solved incidence gives the same geometric tests. The two readings separate rows because the directions are not aligned. -/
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
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}


variable {M N D : X → X → Prop} {h : X} {B W : X → Prop} {A : X → X → X → X → Prop}
variable {G F H : (X → X → Prop) → Prop}

theorem datum_links (d : Datum K e f o) : Equivalent (Links K) (KernelEdges K) :=
  fun _ _ => ⟨fun r => r.elim id (fun h => d.spine.symmetric h),Or.inl⟩

theorem links_tests (d : Datum K e f o) : DualTests (Links K) e f o :=
  move_tests (datum_input d).near.tests (fun x y => (datum_links d x y).symm)

theorem links_swing (d : Datum K e f o) : Swing K e f o := by
  have p := (links_tests d).1.geometry.spine
  intro x _
  obtain ⟨D,y,t,_,xy,r,_⟩ := datum_moves d x
  have ry : Radial (Links K) e y := r.imp id fun h ⟨z,u,v⟩ =>
    h ⟨z,(datum_links d e z).mp u,(datum_links d y z).mp v⟩
  obtain ⟨z,k⟩ := t.2.1 f
  have rev : Transport K (Reverse D) := ⟨t.2.1,t.1,fun a b z => (t.2.2 a b z).symm⟩
  exact ⟨z,⟨_,rev,k⟩,slice_silence p.origin (Transport.links t).flip k xy ((p.low y).mp ry)⟩

theorem datum_window (d : Datum K e f o) : Window K e f o := by
  have p := (links_tests d).1.geometry.spine
  refine ⟨(datum_input d).near.unit_row,p.origin,(p.low e).mp (.inl rfl),?_,
    column_access p,swap_access p,links_swing d⟩
  obtain ⟨g,a,c,v⟩ := datum_iff.mp d
  intro x
  obtain ⟨z,_,k,_⟩ := dual_value g a c true x e
  exact ⟨z,(v x e z).mpr k⟩

theorem Window.marks (w : Window K a b c) (d : Datum K e f o) : c=o ∧ a=e := by
  have p := (links_tests d).1.geometry.spine
  have eq := p.pin w.2.1
  subst c
  exact ⟨rfl,datum_functional d o e a e (w.1 e) ((datum_input d).near.unit_row e)⟩

theorem Window.upright (w : Window K e f o) : ¬ Origin (Links K) f := by
  obtain ⟨_,t,h,_⟩ := w.2.2.2.2.2.1.1
  exact fun no => w.active (((probe_bridge t).origin h).mpr no)

theorem Window.reframe (w : Window K e f o) (p : Spine (Links K) e i o) :
    Spine (Links K) e f o := by
  have n := w.upright
  have cross : ¬ Aligned (Links K) f e :=
    fun k => p.own_probe p.unit ((p.aligned_probe n p.unit k _ _).mp w.2.2.1)
  have j (x y : X) (l : Same (Links K) e x y) (r : Same (Links K) f x y) :=
    p.separates n p.unit cross r l
  have sums := sum_laws p
  have m := natural_shift sums n w.2.2.1
  have me := (sums.reversible.zero p.origin e).2
  have t (x : X) : ∃ b, ShiftEntry (Links K) e f o x e b := by
    obtain ⟨_,a,_,ra,k,_⟩ := entry_total p x e
    obtain ⟨b,ab⟩ := m.total a
    exact ⟨b,a,_,ra,k,m,me,ab⟩
  exact (w.site p.thin j t).spine m me p.unit

theorem Window.tests (w : Window K e f o) (d : DualTests (Links K) e i o) :
    DualTests (Links K) e f o :=
  ⟨plane_tests (spine_geometry (w.reframe d.1.geometry.spine) d.1.geometry.anchor),d.2⟩

#print axioms datum_links
#print axioms links_tests
#print axioms links_swing
#print axioms datum_window
#print axioms Window.marks
#print axioms Window.upright
#print axioms Window.reframe
#print axioms Window.tests
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
