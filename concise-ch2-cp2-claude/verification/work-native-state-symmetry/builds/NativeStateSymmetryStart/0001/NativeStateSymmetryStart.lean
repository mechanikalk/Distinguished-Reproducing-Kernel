import NativeStateSymmetryUniqueness

/-! The unmarked tests produce a starting triple on the original pivot axis. Starting triples recover all restrictions of the previous construction. -/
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
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def Start (Q : X → X → Prop) (e f o : X) :=
  WeakSketch Q e f o ∧ Commute Q ∧ ContactUnit Q e

def ReturnsAll (K : X → X → X → Prop) :=
  ∃ e f o, Start (KernelEdges K) e f o ∧ Agree K (Build (KernelEdges K) e f o)

theorem start_iff : Start Q e f o ↔ Presents Q e f o := by
  constructor
  · rintro ⟨s,c,r⟩
    have p := s.spine
    exact (commute_presents p).mpr ⟨axial_normal p (.inl rfl) ((contact_iff p).mp r),c⟩
  · intro h
    have p := h.realizes.spine
    have v := (mark_iff p).mp ⟨f,o,h⟩
    exact ⟨weak_sketch_iff.mpr p,v.1,v.2.1⟩

theorem start_pivot (p : WeakSketch Q e f o) (c : Commute Q) (r : ContactUnit Q a) :
    ∃ b i, Radial Q e b ∧ Start Q b i o := by
  obtain ⟨b,i,s,m,v⟩ := contact_direction p.spine r
  exact ⟨b,i,v,start_iff.mpr ((commute_presents s).mpr ⟨m,c⟩)⟩

theorem has_start : Admissible Q ↔ ∃ e f o, Start Q e f o :=
  admissible_iff.trans (exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => start_iff.symm)

theorem Start.recovers (h : Start Q e f o) :
    Sketch Q e f o ∧ PivotMoves Q e o ∧ Paired.Frame (Mask Q e o) e f o ∧
    Responds (Mask Q e o) e f o ∧ RealizesTable Q e f o (Build Q e f o) ∧
    Generates (Build Q e f o) e f o ∧ Agree (Build Q e f o) (RestoreTable Q e) := by
  have m := start_iff.mp h
  obtain ⟨_,_,_,_,_,v⟩ := m.realizes.anchor
  have p := h.1.spine
  have l : ∃ x, Q e x := ⟨_,p.symmetric v⟩
  have s := sketch_iff.mpr ⟨p,l⟩
  exact ⟨s,s.pivot_moves,incidence_frame p l,m,m.realizes,generates_iff.mpr m.realizes.1,
    m.realizes.restore⟩

theorem start_realizes : RealizesTable Q e f o K ↔ Start Q e f o ∧ Agree K (Build Q e f o) := by
  refine ⟨fun m => ⟨start_iff.mpr m.presents,m.exact⟩,?_⟩
  rintro ⟨s,k⟩
  have d := start_iff.mp s
  have p := s.1.spine
  have c : Abelian Q e f := (commute_abelian p).mp s.2.1
  have t : Agree K (Dual Q e true) :=
    fun x y z => (k x y z).trans (d.realizes.dual x y z)
  exact ⟨(regenerate p d.realizes.anchor c t (L:=Dual Q e false)
    (fun _ _ _ => Iff.rfl)).1,fun x y => (d.realizes.2 x y).trans (k.edges x y).symm⟩

theorem returns_all_iff : ReturnsAll K ↔ Recovered K := by
  refine exists_congr fun e => exists_congr fun f => exists_congr fun o => ?_
  exact (start_realizes (Q:=KernelEdges K) (K:=K) (e:=e) (f:=f) (o:=o)).symm.trans
    (Iff.trans ⟨fun h => h.1,datum_table⟩ fixed_datum.symm)

theorem raw_solution :
    Solution Q K ↔ ReturnsAll K ∧ Equivalent Q (KernelEdges K) := by
  constructor
  · rintro ⟨e,f,o,h⟩
    exact ⟨returns_all_iff.mpr ⟨_,_,_,fixed_datum.mpr h.1⟩,h.2⟩
  · rintro ⟨t,v⟩
    obtain ⟨_,_,_,m⟩ := returns_all_iff.mp t
    exact ⟨_,_,_,fixed_datum.mp m,v⟩

#print axioms Start
#print axioms ReturnsAll
#print axioms start_iff
#print axioms start_pivot
#print axioms has_start
#print axioms Start.recovers
#print axioms start_realizes
#print axioms returns_all_iff
#print axioms raw_solution
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
