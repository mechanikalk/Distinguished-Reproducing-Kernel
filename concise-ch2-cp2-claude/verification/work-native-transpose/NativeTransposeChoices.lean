import NativeTransposeArithmetic

/-! Classify all live measurement fixed points returning a given compact table without prescribing a frame to the decoder. -/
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

def ReadsTable (A K : X → X → X → Prop) :=
  LiveReading A ∧ CellReturn A ∧ Agree (FromCells A MovementCell) K

theorem Reconstructs.pins (h : Reconstructs Q e f o K) (v : Reconstructs P a i j K) :
    o=j ∧ e=a :=
  (transpose_model.mpr (h.under h.both.1)).1.1.pins
    (transpose_model.mpr (v.under v.both.1)).1.1 (fun _ _ _ t => t)

theorem Reconstructs.reads (h : Reconstructs Q e f o K) :
    ReadsTable A K ↔ MotionGraph Q e f o A := by
  constructor
  · rintro ⟨l,c,g⟩
    obtain ⟨a,i,j,m,v⟩ := cell_fixed.mp ⟨l,c⟩
    have r := reading_frame m v
    have w : Reconstructs (Flow.Contact A) a i j K :=
      direct_dual.mpr ⟨motion_test.mp m,fun x y z => (g x y z).symm.trans
        ((r.read MovementCell _ (fun s => movement_cell s.1.spine)) x y z)⟩
    obtain ⟨rfl,rfl⟩ := h.pins w
    have u : Equivalent Q (Flow.Contact A) :=
      fun x y => (h.both.1 x y).trans (w.both.1 x y).symm
    exact (motion_channel h.motions.motion.marked).mpr (((motion_channel m.marked).mp v).imp
      (fun s x y z => (s x y z).trans (u.quadrance _ true x y z).symm)
      (fun s x y z => (s x y z).trans (u.spread _ true x y z).symm))
  intro v
  have t := h.decode v
  exact ⟨t.live,t.fixed,t.compact⟩

theorem separate_graphs (s : Start Q e f o) : ¬ Agree (MotionQ Q e f o) (MotionT Q e f o) := by
  intro v
  have p := s.1.spine
  have a := s.from_contact
  have n := read_gram p a (near_form p)
  have q : Agree (MotionQ Q e f o) (quadrance Q e true) :=
    fun x y z => exists_congr fun t => n x y z t
  have t : Agree (MotionQ Q e f o) (spread Q e true) :=
    fun x y z => (v x y z).trans (exists_congr fun u => n x y u z)
  have d := flag_drawing p a ((commute_abelian p).mp s.2.1)
  have m := (planar_iff.mp d.plane).mobile d.spine.origin
  have h := m.read (on_flags p a (.inl q))
  have b := flag_lift p
  exact (h.second.mpr (fun x y z => (t _ _ _).trans
    (b.spread p (a:=east p) (b:=north p) (c:=center p) rfl rfl rfl a true).symm))
    (h.first.mpr (fun x y z => (q _ _ _).trans
      (b.quadrance p (a:=east p) (b:=north p) (c:=center p) rfl rfl rfl a true).symm))

theorem Reconstructs.two (h : Reconstructs Q e f o K) :
    ReadsTable (MotionQ Q e f o) K ∧ ReadsTable (MotionT Q e f o) K ∧
    ¬ Agree (MotionQ Q e f o) (MotionT Q e f o) ∧
    ∀ A, ReadsTable A K ↔ Agree A (MotionQ Q e f o) ∨ Agree A (MotionT Q e f o) :=
  ⟨h.reads.mpr (.inl fun _ _ _ => Iff.rfl),h.reads.mpr (.inr fun _ _ _ => Iff.rfl),
    separate_graphs (direct_dual.mp h).1,fun _ => h.reads⟩

theorem reads_datum : (∃ A, ReadsTable A K) ↔ HasTranspose K := by
  constructor
  · rintro ⟨A,l,c,g⟩
    obtain ⟨e,f,o,d⟩ := live_bootstrap.mp ⟨l,c⟩
    have v := (d.test.model).replace (fun x y z => (g x y z).symm)
    exact ⟨_,_,_,transpose_model.mpr (v.under v.both.1)⟩
  rintro ⟨_,_,_,h⟩
  exact ⟨_,(transpose_model.mp h).two.1⟩

theorem ReadsTable.unique (h : ReadsTable A K) (k : ReadsTable A L) : Agree K L :=
  fun x y z => (h.2.2 x y z).symm.trans (k.2.2 x y z)

#print axioms ReadsTable
#print axioms Reconstructs.pins
#print axioms Reconstructs.reads
#print axioms separate_graphs
#print axioms Reconstructs.two
#print axioms reads_datum
#print axioms ReadsTable.unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
