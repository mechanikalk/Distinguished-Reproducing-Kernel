import NativeRelationalFrameOrder

/-! One graph, either quadrance or spread, determines the least and greatest compatible tables, even when the intermediate tables lose different labels. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational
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

theorem extract_residue (g : Agree K L) : Agree (Residue K) (Residue L) := by
  intro x y z
  have r (u v) : ConstantRow K u v ↔ ConstantRow L u v := forall_congr' fun t => g u t v
  exact and_congr (g x y z) (or_congr (exists_congr fun w => r z w) (r x z))

theorem completion_below (h : Fits K) (t : Fits L) (s : Subtable K L)
    (g : Equivalent (KernelEdges K) (KernelEdges L)) :
    Agree (RestoreLabels K) (RestoreLabels L) ∧ Agree (Residue K) (Residue L) := by
  have r := t.restore
  have a : Completion K (RestoreLabels L) :=
    ⟨r.1,fun x y z v => r.2.1 _ _ _ (s x y z v),fun x y => (r.2.2 x y).trans (g x y).symm⟩
  have hm := completion_residue h.restore
  have rm := completion_residue r
  exact ⟨fun x y z => (completion_restored a x y z).symm,
    fun x y z => (hm x y z).trans ((extract_residue (completion_restored a) x y z).symm.trans
      (rm x y z).symm)⟩

theorem residue_reading (A K : X → X → X → Prop) (h : Reading K A) :
    Reading (Residue K) A :=
  have m := read_change (residue_edges K) (residue_rows K)
  h.imp (fun a x y z => (a x y z).trans (m.1 _ _ _))
    (fun a x y z => (a x y z).trans (m.2 _ _ _))

theorem Fits.ends (h : Fits K) (l : Fits L) (v : Reading K A) (w : Reading L A) :
    Subtable (Residue K) L ∧ Subtable L (RestoreLabels K) := by
  have t := (h.same l v w).1
  have g := (completion_interval l.restore.1 l.restore.2.1).mp l.restore
  exact ⟨fun x y z a => g x y z ((extract_residue t x y z).mp
    ((completion_residue h.restore x y z).mp a)),
    fun x y z a => (t x y z).mpr (l.restore.2.1 _ _ _ a)⟩

theorem minimal_same (h : Minimal K) (l : Minimal L) (v : Reading K A) (w : Reading L A) :
    Agree K L :=
  fun x y z => ⟨fun k => (h.1.ends l.1 v w).1 _ _ _ (((minimal_iff.mp h).2 x y z).mp k),
    fun k => (l.1.ends h.1 w v).1 _ _ _ (((minimal_iff.mp l).2 x y z).mp k)⟩

theorem maximal_same (h : Maximal K) (l : Maximal L) (v : Reading K A) (w : Reading L A) :
    Agree K L := by
  have a := (restore_iff.mp (maximal_iff.mp h)).2
  have b := (restore_iff.mp (maximal_iff.mp l)).2
  exact fun x y z => (a x y z).trans (((h.1.same l.1 v w).1 x y z).trans (b x y z).symm)

theorem Fits.endpoints (h : Fits K) (v : Reading K A) :
    Minimal (Residue K) ∧ Reading (Residue K) A ∧
    Maximal (RestoreLabels K) ∧ Reading (RestoreLabels K) A ∧
    ∀ L, Fits L → Reading L A → Subtable (Residue K) L ∧ Subtable L (RestoreLabels K) := by
  obtain ⟨⟨_,_,_,m⟩,s,g⟩ := h.restore
  have d := fixed_datum.mp m
  exact ⟨h.minimum,residue_reading _ _ v,maximal_iff.mpr h.restore.1,
    (datum_sound d).projected.mp (subtable_projected d s g v),
    fun _ l w => h.ends l v w⟩

#print axioms extract_residue
#print axioms completion_below
#print axioms residue_reading
#print axioms Fits.ends
#print axioms minimal_same
#print axioms maximal_same
#print axioms Fits.endpoints
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational
