import NativePolarReturnPencilBase

/-! Every live axial probe separates the marked point from each different axial point. Transport this test to separate every pair on the pencil. -/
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

variable (d : PencilSketch Q e f o)
include d

theorem PencilSketch.image (m : Generation.Parallel Q M) (mo : M o o) (mx : M x y)
    (rx : Radial Q e x) : Radial Q e y :=
  (d.low _).mpr ((m.compare d.upright mo mx).mp (d.bottom rx))

theorem PencilSketch.only_unit (rb : Radial Q e b) (away : ¬ CommonNeighbor Q e x)
    (h : Same Q b e x) : False := by
  have miss : ¬ Q b e := by
    intro v
    have g := d.symm _ _ v
    exact away ⟨b,g,(h _ (.inl rfl)).mp g⟩
  apply d.unit
  intro t hit
  obtain ⟨y,ry,ty⟩ := d.read t
  have ey := d.symm _ _ ((ty e (.inl rfl)).mpr (d.symm _ _ hit))
  have r : Radial Q b y := by
    right
    rintro ⟨w,bw,yw⟩
    obtain ⟨z,rz,wz⟩ := d.read w
    have bz := d.symm _ _ ((wz b rb).mpr (d.symm _ _ bw))
    have zy := (wz y ry).mpr (d.symm _ _ yw)
    exact miss (rz.resolve_right (fun no => no ⟨y,ey,zy⟩) ▸ bz)
  exact away ⟨y,ey,(h _ r).mp ey⟩

theorem PencilSketch.inclusion (ra : Radial Q e a) (na : ¬ Origin Q a)
    (rx : Radial Q e x) : Radial Q a x := by
  obtain ⟨_,m,mo,ma⟩ := d.move a ra na
  obtain ⟨y,my⟩ := m.onto x
  rcases d.image (parallel_reverse m) mo my rx with eq|away
  · subst y
    exact .inl (d.identify ra ((m.compare d.unit ma my).mp ident) (d.bottom rx)).symm
  right
  rintro ⟨t,at',xt⟩
  obtain ⟨b,rb,s⟩ := d.read t
  have ab := d.symm _ _ ((s a ra).mpr (d.symm _ _ at'))
  have xb := d.symm _ _ ((s x rx).mpr (d.symm _ _ xt))
  have nb : ¬ Origin Q b := fun z => z a (d.symm _ _ ab)
  apply d.only_unit rb away
  apply (m.compare nb ma my).mpr
  intro w rw
  exact ⟨fun g => (rw.resolve_right (fun no => no ⟨a,d.symm _ _ ab,d.symm _ _ g⟩)) ▸ xb,
    fun g => (rw.resolve_right (fun no => no ⟨x,d.symm _ _ xb,d.symm _ _ g⟩)) ▸ ab⟩

theorem PencilSketch.pin_bridge (g : Bridge Q Q D) : D o o := by
  obtain ⟨_,t⟩ := g.left o
  exact d.pin ((g.origin t).mp d.origin) ▸ t

theorem PencilSketch.dual_silent (ny : ¬ Origin Q y) (hy : Same Q e o y)
    (hx : Same Q y o x) : Same Q f o x := by
  obtain ⟨_,g,ef,fe,_⟩ := d.exchange
  obtain ⟨_,gy⟩ := g.left y
  obtain ⟨_,gx⟩ := g.left x
  have oo := d.pin_bridge g
  have r := (d.low _).mpr (g.same ef oo gy hy)
  have n := fun h => ny ((g.origin gy).mpr h)
  exact g.flip.same fe oo gx (fun k rk => g.same gy oo gx hx k (d.inclusion r n rk))

#print axioms PencilSketch.image
#print axioms PencilSketch.only_unit
#print axioms PencilSketch.inclusion
#print axioms PencilSketch.pin_bridge
#print axioms PencilSketch.dual_silent
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
