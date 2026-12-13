import NativeCellDual

/-! A single active point with silent transverse reading forces that
reading at the pivot. Resolution already pins the origin, and no slide
is required to identify the silent class with the pivot orbit. -/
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


def Gap (Q : X → X → Prop) (f o : X) :=
  ∃ x, ¬ Origin Q x ∧ Same Q f o x

namespace MotionCore
variable (d : MotionCore Q e f o)
include d

theorem quiet_image (h : Quiet Q f o x) : ImagePoint Q e o x := by
  obtain ⟨_,i,_,k⟩ := d.read x
  exact (k _ h ident).symm ▸ i

theorem quiet_unique (a : Quiet Q f o x) (b : Quiet Q f o y)
    (s : Same Q e x y) : x=y := by
  obtain ⟨_,_,_,k⟩ := d.read y
  exact (k x a s).trans (k y b ident).symm

theorem quiet_low (h : Same Q f o x) : Quiet Q f o x :=
  fun t r _ v => d.origin _ ((h t r).mpr v)

theorem pin_origin (hx : Origin Q x) : x=o :=
  d.quiet_unique (fun _ _ _ => hx _) (fun _ _ _ => d.origin _)
    (fun _ _ => ⟨fun g => (hx _ g).elim,fun g => (d.origin _ g).elim⟩)

theorem bridge_origin (m : Bridge Q Q M) : M o o := by
  obtain ⟨_,h⟩ := m.left o
  exact d.pin_origin ((m.origin h).mp d.origin) ▸ h

theorem quiet_detects : Detects Q e f := by
  intro x n
  have h := d.quiet_unique (x:=x) (y:=o) (fun t r _ => n t (.inr r))
    (fun _ _ _ => d.origin _) (fun t r => ⟨fun u => (n t (.inl r) u).elim,
      fun u => (d.origin t u).elim⟩)
  exact h.symm ▸ d.origin

theorem gap_unit (g : Gap Q f o) : ¬ Origin Q e := by
  obtain ⟨x,nx,_⟩ := g
  exact fun he => nx (fun y v => d.active ⟨x,y,v⟩ he)

theorem gap_high (g : Gap Q f o) : ¬ Origin Q f := by
  obtain ⟨_,m,h,_⟩ := d.exchange
  exact fun hf => d.gap_unit g ((m.origin h).mpr hf)

theorem gap_axis (g : Gap Q f o) : Same Q f o e := by
  have nf := d.gap_high g
  obtain ⟨_,nx,h⟩ := g
  rcases d.quiet_image (d.quiet_low h) with rfl|⟨_,m,mo,me⟩
  · exact (nx d.origin).elim
  exact (m.compare nf mo me).mpr h

theorem gap_iff : Gap Q f o ↔ ¬ Origin Q e ∧ Same Q f o e :=
  ⟨fun g => ⟨d.gap_unit g,d.gap_axis g⟩,fun h => ⟨e,h⟩⟩

theorem gap_low (g : Gap Q f o) (x : X) : ImagePoint Q e o x ↔ Same Q f o x := by
  refine ⟨?_,fun h => d.quiet_image (d.quiet_low h)⟩
  rintro (rfl|⟨_,m,mo,mx⟩)
  · exact ident
  exact (m.compare (d.gap_high g) mo mx).mp (d.gap_axis g)

theorem gap_quiet (g : Gap Q f o) (x : X) : ImagePoint Q e o x ↔ Quiet Q f o x :=
  ⟨fun h => d.quiet_low ((d.gap_low g x).mp h),d.quiet_image⟩

theorem gap_unique (g : Gap Q f o) (ix : ImagePoint Q e o x) (iy : ImagePoint Q e o y)
    (s : Same Q e x y) : x=y :=
  d.quiet_unique ((d.gap_quiet g x).mp ix) ((d.gap_quiet g y).mp iy) s

theorem gap_image (g : Gap Q f o) (m : Generation.Parallel Q M) (mo : M o o)
    (mx : M x y) : ImagePoint Q e o x ↔ ImagePoint Q e o y :=
  (d.gap_low g x).trans ((m.compare (d.gap_high g) mo mx).trans (d.gap_low g y).symm)

theorem gap_cross (g : Gap Q f o) {T : X → X → X → Prop}
    (s : ProbeSum Q T) : Crossing Q e f := by
  intro x y
  obtain ⟨a,ia,ax,_⟩ := d.read x
  obtain ⟨_,m,ef,fe,_⟩ := d.exchange
  obtain ⟨w,my⟩ := m.left y
  obtain ⟨b,ib,by',_⟩ := d.read w
  obtain ⟨v,mv⟩ := m.right b
  have hv := m.flip.same ef (d.bridge_origin m.flip) mv ((d.gap_low g _).mp ib)
  have vy := m.flip.same fe mv my by'
  obtain ⟨z,az⟩ := s.total a v
  exact ⟨z,link (flip ax) (s.compatible (d.gap_unit g) ident hv (s.zero d.origin a).2 az),
    link (s.compatible (d.gap_high g) (flip ((d.gap_low g _).mp ia)) ident az
      (s.zero d.origin v).1) vy⟩

end MotionCore

#print axioms Gap
#print axioms MotionCore.quiet_image
#print axioms MotionCore.quiet_unique
#print axioms MotionCore.quiet_low
#print axioms MotionCore.pin_origin
#print axioms MotionCore.bridge_origin
#print axioms MotionCore.quiet_detects
#print axioms MotionCore.gap_unit
#print axioms MotionCore.gap_high
#print axioms MotionCore.gap_axis
#print axioms MotionCore.gap_iff
#print axioms MotionCore.gap_low
#print axioms MotionCore.gap_quiet
#print axioms MotionCore.gap_unique
#print axioms MotionCore.gap_image
#print axioms MotionCore.gap_cross
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
