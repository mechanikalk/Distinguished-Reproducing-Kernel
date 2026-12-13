import NativeRechartAtlas

/-! The entry rows supply both a separating family of axial readings and a forward shift returning a point to the origin. -/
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

def EntryRows (Q : X → X → Prop) (e f o : X) :=
  ∀ y w, ∃ u z, RowChart Q e f o o y u ∧ ChartVector Q e o o y u w z

theorem EntryRows.offset (r : EntryRows Q e f o) (ra : Radial Q e a) :
    ∃ M v, AlongPencil Q f M ∧ M o a ∧ M v o := by
  obtain ⟨_,_,row,_⟩ := r a o
  obtain ⟨_,offset,_⟩ := row o
  obtain ⟨_,m,h,t⟩ := offset.2 ra
  exact ⟨_,_,m,h,t⟩

theorem EntryRows.projection (r : EntryRows Q e f o) (ho : Origin Q o) (x : X) :
    ∃ a, ImagePoint Q e o a ∧ Radial Q e a ∧ Quiet Q f o a ∧ MatchesOrbit Q e o a x := by
  obtain ⟨_,_,_,a,_,_,_,_,h,t,_⟩ := r e x
  obtain ⟨_,_,m,l,_⟩ := r.offset h.1
  have i : ImagePoint Q e o a := by
    rcases t with ⟨z,_⟩|⟨_,n,b,c,_⟩
    · exact .inl z
    · exact .inr ⟨_,n,b,c⟩
  exact ⟨a,i,h.1,fun _ k _ v => ho _ ((m.stays l _ k).mpr v),orbit_match h⟩

theorem EntryRows.resolve (r : EntryRows Q e f o) (ho : Origin Q o)
    (no : ∀ x, ¬ Q x o) (di : Distinguished Q e f o) : Resolve Q e f o := by
  have reach {x : X} (rx : Radial Q e x) : ImagePoint Q e o x := by
    obtain ⟨_,i,t,q,m⟩ := r.projection ho x
    exact (di x _ (.inr rx) t q i (fun _ h g => (m _ h g).symm)).symm ▸ i
  intro x
  obtain ⟨a,i,t,q,m⟩ := r.projection ho x
  refine ⟨a,i,?_,fun b k l => di b a (.inl k) t q i (fun _ h g =>
    (l _ h).trans (m _ h g).symm)⟩
  intro y h
  rcases reach h with rfl|w
  · exact ⟨fun v => (no _ v).elim,fun v => (no _ v).elim⟩
  exact m _ h w

theorem entry_spine (ho : Origin Q o)
    (sy : ∀ {x y}, Q x y → Q y x) (ax : ExchangeAxes Q e f) (rot : Rotation Q e o)
    (di : Distinguished Q e f o) (r : EntryRows Q e f o) : Spine Q e f o := by
  have d : MotionCore Q e f o :=
    ⟨ho,fun _ => sy,ax,rot,r.resolve ho (fun _ k => ho _ (sy k)) di⟩
  obtain ⟨_,_,row,_⟩ := r e o
  obtain ⟨_,⟨⟨k,_,nk,_⟩,_⟩,_⟩ := row o
  have active : ¬ Origin Q e := fun he => nk (fun y v => d.active ⟨k,y,v⟩ he)
  obtain ⟨M,v,m,me,mv⟩ := r.offset (.inl rfl)
  have g : Gap Q f o := ⟨e,active,m.stays me⟩
  have iv := (d.gap_low g v).mpr (flip (m.stays mv))
  rcases iv with rfl|⟨N,n,fix,nv⟩
  · exact (axis_live d g (m.keep active ident mv me)).elim
  obtain ⟨b,nb⟩ := n.onto e
  have live : ¬ Origin Q b := by
    intro hb
    obtain rfl := d.pin_origin hb
    exact axis_live d g ((n.compare active fix nb).mp ident)
  have h : PivotMove Q e f o b (Via N M) :=
    ⟨along_via n (d.gap_high g) m,⟨v,o,nv,mv,fix⟩,⟨o,e,fix,me,nb⟩,live⟩
  exact h.spine d

#print axioms EntryRows
#print axioms EntryRows.offset
#print axioms EntryRows.projection
#print axioms EntryRows.resolve
#print axioms entry_spine
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
