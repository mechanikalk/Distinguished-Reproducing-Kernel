import NativePolarReturnMotion
import NativePolarReturnOrbit

/-! Read motion images to move an oblique slide. Only images of the transverse point are needed when testing silence. -/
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

variable (d : MotionSketch Q e f o)
include d

theorem MotionSketch.align (nr : ¬ Origin Q r) (m : Slide Q r M) (my : M o y)
    (ny : ¬ Same Q e o y) (x : X) : ∃ N u, Slide Q r N ∧ N o u ∧ Same Q e u x := by
  obtain ⟨a,ia,s,_⟩ := d.read x
  rcases ia with rfl|⟨_,k,ko,ka⟩
  · exact ⟨Eq,_,⟨unchanged Q,by rintro _ _ rfl; exact ident⟩,rfl,s⟩
  obtain ⟨b,ib,t,_⟩ := d.read y
  rcases ib with rfl|⟨_,l,lo,lb⟩
  · exact (ny t).elim
  have w := chain_parallel (parallel_reverse l) k
  obtain ⟨u,g⟩ := w.total y
  have s' := (w.compare d.unit (x:=b) (u:=a) ⟨e,lb,ka⟩ g).mp t
  exact ⟨_,u,via_motion (parallel_reverse w) nr m,⟨o,y,⟨o,lo,ko⟩,my,g⟩,link (flip s') s⟩

theorem MotionSketch.cross (nr : ¬ Origin Q r) (m : Slide Q r M) (my : M o y)
    (ny : ¬ Same Q e o y) : Crossing Q e r := by
  intro x z
  obtain ⟨_,_,k,ka,ax⟩ := d.align nr m my ny x
  obtain ⟨_,_,l,lb,bz⟩ := d.align nr m my ny z
  obtain ⟨w,lz⟩ := l.onto z
  have v := (l.compare d.unit lb lz).mpr bz
  obtain ⟨_,kv⟩ := k.total w
  exact ⟨_,link (flip ax) ((k.compare d.unit ka kv).mp v),
    link (flip (k.along kv)) (l.along lz)⟩

variable (incl : ∀ {a x}, ImagePoint Q e o a → ¬ Origin Q a → ImagePoint Q e o x → Radial Q a x)
include incl

theorem MotionSketch.dual_silent (ny : ¬ Origin Q y) (hy : Same Q e o y)
    (hx : Same Q y o x) : ImagePoint Q e o x := by
  obtain ⟨_,g,ef,fe,_⟩ := d.exchange
  obtain ⟨_,gy⟩ := g.left y
  obtain ⟨_,gx⟩ := g.left x
  have oo := d.pin_bridge g
  have r := (d.low _).mpr (g.same ef oo gy hy)
  have n := fun h => ny ((g.origin gy).mpr h)
  apply (d.quiet _).mpr
  intro t _ it hit
  obtain ⟨_,gt⟩ := g.left t
  have u := image_under g fe oo gt it (fun _ h => d.pin h) d.origin
  exact d.origin _ ((g.same gy oo gx hx _ (incl r n u)).mpr ((g.edge gx gt).mp hit))

theorem MotionSketch.oblique (nx : ¬ ImagePoint Q e o x) :
    ∃ r, Crossing Q e r ∧ ∀ u v, Same Q r u v → (Q x u ↔ Q x v) := by
  obtain ⟨_,_,g,gx,rx,_⟩ := d.orbits x
  obtain ⟨r,gr⟩ := g.right e
  obtain ⟨y,gy⟩ := g.right f
  have nr : ¬ Origin Q r := fun h => d.unit ((g.origin gr).mp h)
  have ny : ¬ Origin Q y := fun h => d.upright ((g.origin gy).mp h)
  have go := d.pin_bridge g
  have sep : ¬ Same Q e o y :=
    fun sy => nx (d.dual_silent incl ny sy (g.flip.same gy go gx (d.bottom rx)))
  obtain ⟨_,j,ef,fe,_⟩ := d.exchange
  obtain ⟨_,m,u⟩ := d.launch.1
  have t := via_slide g gr (via_slide j ef m)
  refine ⟨r,d.cross nr t ⟨o,f,go,⟨o,e,d.pin_bridge j,u,fe⟩,gy⟩ sep,?_⟩
  intro u v same
  obtain ⟨_,gu⟩ := g.left u
  obtain ⟨_,gv⟩ := g.left v
  have eq := g.same gr gu gv same _ (incl (image_self Q e o) d.unit rx)
  exact ⟨fun h => d.symm _ _ ((g.edge gv gx).mpr (eq.mp ((g.edge gu gx).mp (d.symm _ _ h)))),
    fun h => d.symm _ _ ((g.edge gu gx).mpr (eq.mpr ((g.edge gv gx).mp (d.symm _ _ h))))⟩

#print axioms MotionSketch.align
#print axioms MotionSketch.cross
#print axioms MotionSketch.dual_silent
#print axioms MotionSketch.oblique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
