import NativeSightJoint

/-! The two readings constrain every column. A successful rule supplies the slide, and preservation under all readings recovers the pins and exchange. -/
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

theorem ColumnAccess.anchor (c : ColumnAccess Q e o) (ho : Origin Q o)
    (r : SameRow Q x o) : x=o := by
  have hx : Origin Q x := fun t h => ho t ((r t).mp h)
  have rx : Radial Q e x := zero_axis hx
  rcases ((c x rx).2 x).mpr rfl with ⟨h,_⟩|⟨_,m,mo,a,_⟩
  · exact h
  exact (((c x rx).2 o).mp (.inr ⟨_,parallel_saturate m,⟨_,mo,fun _ => Iff.rfl⟩,
    ⟨_,a,fun _ => Iff.rfl⟩,⟨_,a,r⟩⟩)).symm

theorem Window.active (w : Window K e f o) : ¬ Origin (Links K) e := by
  intro he
  have eq := w.2.2.2.2.1.collapse w.2.1 he e
  have h : ConstantRow K o o := eq ▸ w.1
  exact w.2.1 o (.inl ⟨o,o,h o,h⟩)

theorem Window.sweep (w : Window K e f o) (x : X) (s : Same (Links K) e e x) :
    ∃ D y, Bridge (Links K) (Links K) D ∧ D x y ∧ Same (Links K) f o y := by
  obtain ⟨_,⟨D,d,k⟩,q⟩ := w.2.2.2.2.2.2 x s
  obtain ⟨y,h⟩ := d.2.1 x
  exact ⟨_,y,(Transport.links d).flip,h,slice_silence w.2.1 (Transport.links d).flip k h q⟩

theorem Window.site (w : Window K e f o) (thin : Thin (Links K))
    (joint : ∀ x y, Same (Links K) e x y → Same (Links K) f x y → SameRow (Links K) x y)
    (tick : ∀ x, ∃ b, ShiftEntry (Links K) e f o x e b) : WeakSite (Links K) e f o := by
  have ho := w.2.1
  have c := w.2.2.2.2.1
  have zero (x : X) (a : Same (Links K) f o x) (b : Same (Links K) e o x) : x=o :=
    ColumnAccess.anchor c ho (joint x o (flip b) (flip a))
  have ax := access_exchange (fun h => links_swap h) joint w.2.2.2.2.2.1
  obtain ⟨_,_,_,_,_,m,me,_⟩ := tick e
  have col (x : X) : ∃ a, Radial (Links K) e a ∧ SameProbes (Links K) x e a e := by
    obtain ⟨_,a,_,r,h,_⟩ := tick x
    exact ⟨a,r,h⟩
  exact ⟨ho,fun _ => links_swap,thin,ax,fun {_} => zero _,c.unit,
    column_centred_local ho (fun _ _ => links_swap) zero m me c col,w.sweep⟩

theorem Reflects.site (m : Reflects K) (w : Window K e f o) : WeakSite (Links K) e f o := by
  apply w.site m.thin (m.joint w)
  intro x
  obtain ⟨z,h⟩ := w.2.2.2.1 x
  exact sight_entry ((m.read w x e z).mp h)

theorem Reflects.spine (m : Reflects K) (w : Window K e f o) : Spine (Links K) e f o := by
  obtain ⟨_,_,_,_,_,r,h,_⟩ := sight_entry ((m.read w o e e).mp (w.1 e))
  exact (m.site w).spine r h w.active

theorem Reflects.derivation (m : Reflects K) (w : Window K e f o) :
    Agree K (Derives (Links K) K e f o) :=
  fun x y z => (m.read w x y z).trans ((sight_read m.thin K e f o x y z).trans
    (consequence_iff (m.spine w) K x y z))

#print axioms ColumnAccess.anchor
#print axioms Window.active
#print axioms Window.sweep
#print axioms Window.site
#print axioms Reflects.site
#print axioms Reflects.spine
#print axioms Reflects.derivation
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
