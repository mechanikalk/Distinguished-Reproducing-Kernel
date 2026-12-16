import SignedShiftReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

/-- Two readings locate a candidate away from the first axis.
    One reading is prescribed on f. At every live direction where
    x agrees with the blank, y must agree with e. -/
def hs_shift_corner (Q : X → X → Prop) (e o f x y : X) :=
  Same Q f x y ∧ ∀ k, ¬ Origin Q k → Same Q k o x → Same Q k e y

/-- Compare one candidate against all transverse corners.
    The quantifiers in both tests range only over points. -/
def hs_shift_point (Q : X → X → Prop) (e o f x y : X) :=
  hs_shift_corner Q e o f x y ∧
  ∀ a b, ¬ Aligned Q e a → hs_shift_corner Q e o f a b →
    ∀ k, ¬ Origin Q k → Same Q k x a → Same Q k y b

theorem hs_shift_start (s : hs_local_plane Q e o f R) : hs_shift_point Q e o f o e :=
  ⟨⟨fun t r => ⟨fun h => (s.2.1 t h).elim,
    fun h => ((hs_shift_marks s).2.2.2 t r h).elim⟩,fun _ _ _ _ _ => Iff.rfl⟩,
    fun _ _ _ h => h.2⟩

theorem hs_shift_close (xy : hs_shift_point Q e o f x y) (yz : SameRow Q y z) :
    hs_shift_point Q e o f x z :=
  ⟨⟨fun t r => (xy.1.1 t r).trans (yz t),
    fun k nk same t r => (xy.1.2 k nk same t r).trans (yz t)⟩,
    fun a b off ab k nk same t r => (yz t).symm.trans (xy.2 a b off ab k nk same t r)⟩

theorem hs_shift_track (s : hs_local_plane Q e o f R) (xy : Same Q f x y) :
    Aligned Q e x ↔ Aligned Q e y := by
  apply (hs_shift_line s x).symm.trans
  apply Iff.trans _ (hs_shift_line s y)
  exact ⟨fun q t r h => q t r ((xy t r).mpr h),fun q t r h => q t r ((xy t r).mp h)⟩

/-- Any actual slide fits every point test. Transverse corners
    have a unique output row as soon as this slide exists. -/
theorem hs_shift_fits (s : hs_local_plane Q e o f R)
    (m : Slide Q f N) (oe : N o e) (xy : N x y) : hs_shift_point Q e o f x y := by
  refine ⟨⟨m.along xy,fun _ nk => (m.toParallel.compare nk oe xy).mp⟩,?_⟩
  intro a b off ab k nk same
  obtain ⟨ne,nf,_⟩ := hs_shift_marks s
  obtain ⟨c,ac⟩ := m.toParallel.total a
  obtain ⟨u,nu,ua⟩ := hs_shift_perp s a
  have low : Same Q u o a := fun t r =>
    ⟨fun h => (s.2.1 t h).elim,fun h => (ua t r h).elim⟩
  have hit := (hs_shift_test s ne u).resolve_right (by
    intro quiet
    obtain ⟨_,_,p,fu⟩ := hs_shift_orbit s nf nu ((hs_shift_dual s u).mp quiet)
    have fa := rsl_read s.1 (rb_shift_back p) fu low
    exact off ((hs_shift_line s a).mp (fun t r h => s.2.1 t ((fa t r).mpr h))))
  obtain ⟨_,p,oc⟩ := hs_shift_all s (pmx_of m.toParallel) oe c
  have row := detects_row (hs_shift_detect s hit) s.1 s.2.1 nf nu p oc
    (link (flip (m.along ac)) ab.1)
    (link (flip ((m.toParallel.compare nu oe ac).mp low)) (ab.2 u nu low))
  exact fun t r => ((m.toParallel.compare nk xy ac).mp same t r).trans (row t)

/-- Any two outputs agreeing on every live direction have the same row. -/
theorem hs_shift_rows (s : hs_local_plane Q e o f R)
    (same : ∀ k, ¬ Origin Q k → Same Q k x y) : SameRow Q x y := by
  intro k
  exact ⟨fun h => (same k (fun z => z x (s.1 _ _ h)) k (.inl rfl)).mp h,
    fun h => (same k (fun z => z y (s.1 _ _ h)) k (.inl rfl)).mpr h⟩

#print axioms hs_shift_corner
#print axioms hs_shift_point
#print axioms hs_shift_start
#print axioms hs_shift_close
#print axioms hs_shift_track
#print axioms hs_shift_fits
#print axioms hs_shift_rows
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
