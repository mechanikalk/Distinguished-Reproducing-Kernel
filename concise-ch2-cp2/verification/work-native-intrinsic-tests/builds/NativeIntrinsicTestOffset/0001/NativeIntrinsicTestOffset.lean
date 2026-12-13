import NativeIntrinsicTestSub

/-! A nonzero denominator at the unit rules out the contact branch. Its row chart supplies a forward shift that returns to the origin. -/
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


theorem offset_balance (ho : Origin Q o) (ne : ¬ Origin Q e) (er : Q e r) (re : Q r e)
    (m : RowMeasure Q e f o e e q t) :
    ∃ M x, AlongPencil Q f M ∧ M o e ∧ M x o := by
  obtain ⟨u,_,_,_,d,_,unit,_,_,_,scale,nd,_⟩ := m
  rcases unit with ⟨h,_⟩|⟨_,z⟩|⟨_,_,chart,_⟩
  · exact (ne h).elim
  · subst u
    rcases scale with ⟨_,rfl⟩|⟨_,h,zero,k,_⟩
    · exact (nd ho).elim
    have nr : ¬ Origin Q r := fun n => n e re
    exact (ho r (((h.compare nr zero k).mpr ident r (.inl rfl)).mpr er)).elim
  obtain ⟨x,w,_⟩ := chart o
  obtain ⟨M,h,a,b⟩ := w.2 (.inl rfl)
  exact ⟨M,x,h,a,b⟩

theorem offset_at_unit (ho : Origin Q o) (ne : ¬ Origin Q e) (er : Q e r) (re : Q r e)
    (g : LocalRead Q e f o A) :
    ∃ M x, AlongPencil Q f M ∧ M o e ∧ M x o := by
  obtain ⟨_,_,m⟩ := g.total e e
  exact offset_balance ho ne er re m

theorem offset_spine (d : MotionCore Q e f o) (ne : ¬ Origin Q e)
    (w : ∃ M x, AlongPencil Q f M ∧ M o e ∧ M x o) : Spine Q e f o := by
  obtain ⟨M,x,m,me,mx⟩ := w
  have g : Gap Q f o := ⟨e,ne,m.stays me⟩
  rcases (d.gap_low g x).mpr (flip (m.stays mx)) with rfl|⟨N,n,no',nx⟩
  · exact (axis_live d g (m.keep ne ident mx me)).elim
  obtain ⟨b,nb⟩ := n.onto e
  have live : ¬ Origin Q b := by
    intro hb
    obtain rfl := d.pin_origin hb
    exact axis_live d g ((n.compare ne no' nb).mp ident)
  have v : PivotMove Q e f o b (Via N M) :=
    ⟨along_via n (d.gap_high g) m,⟨x,o,nx,mx,no'⟩,⟨o,e,no',me,nb⟩,live⟩
  exact v.spine d

#print axioms offset_balance
#print axioms offset_at_unit
#print axioms offset_spine
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
