import NativeTranslationGap

/-! A nonzero silent class prevents a rotation from taking both marks to the same axis. -/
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

def SkewPoint (Q : X → X → Prop) (e f o x : X) := ¬ Same Q e o x ∧ ¬ Same Q f o x

variable (d : MotionCore Q e f o) (g₀ : Gap Q f o)
include d g₀

theorem axis_live : ¬ Same Q e o e := by
  intro h
  exact d.gap_unit g₀ ((d.gap_unique g₀ (.inl rfl) (image_self Q e o) h) ▸ d.origin)

theorem vertical_zero : Same Q e o f := by
  obtain ⟨_,m,ef,fe,_⟩ := d.exchange
  exact m.same fe (d.bridge_origin m) ef (d.gap_axis g₀)

theorem upright_live : ¬ Same Q f o f := by
  obtain ⟨_,m,ef,_,_⟩ := d.exchange
  exact fun h => axis_live d g₀ (m.flip.same ef (d.bridge_origin m.flip) ef h)

theorem vertical_image (u : Same Q e o x) : ImagePoint Q f o x := by
  obtain ⟨_,m,ef,fe,_⟩ := d.exchange
  obtain ⟨w,mw⟩ := m.left x
  have a := (d.gap_low g₀ _).mpr (m.same ef (d.bridge_origin m) mw u)
  exact image_under m.flip fe (d.bridge_origin m.flip) mw a (fun _ => d.pin_origin) d.origin

omit d g₀ in
theorem image_pair (nx : ¬ Origin Q x) (ny : ¬ Origin Q y) (ho : Origin Q o)
    (i : ImagePoint Q e o x) (j : ImagePoint Q e o y) :
    ∃ N, Generation.Parallel Q N ∧ N o o ∧ N x y := by
  rcases i with rfl|⟨_,m,mo,mx⟩
  · exact (nx ho).elim
  rcases j with rfl|⟨_,n,no',ny'⟩
  · exact (ny ho).elim
  exact ⟨_,chain_parallel (parallel_reverse m) n,⟨o,mo,no'⟩,e,mx,ny'⟩

theorem cannot_align (m : Bridge Q Q M) (me : M e x) (mf : M f y)
    (i : ImagePoint Q k o x) (j : ImagePoint Q k o y) : False := by
  have nx : ¬ Origin Q x := fun h => d.gap_unit g₀ ((m.origin me).mpr h)
  have ny : ¬ Origin Q y := fun h => d.gap_high g₀ ((m.origin mf).mpr h)
  obtain ⟨_,n,no',v⟩ := image_pair nx ny d.origin i j
  have a := m.same me (d.bridge_origin m) mf (vertical_zero d g₀)
  exact axis_live d g₀ (m.flip.same me (d.bridge_origin m.flip) me ((n.compare nx no' v).mpr a))

theorem split_reading (x : X) : Same Q e o x ∨ ¬ Same Q e o x := by
  obtain ⟨a,ia,s,_⟩ := d.read x
  rcases ia with rfl|⟨_,m,mo,ma⟩
  · exact .inl s
  exact .inr fun z => axis_live d g₀
    ((m.compare (d.gap_unit g₀) mo ma).mpr (link z (flip s)))

theorem bridge_visible (m : Bridge Q Q M) (me : M e x) (mf : M f y) :
    ¬ Same Q e o x ∨ ¬ Same Q e o y := by
  rcases split_reading d g₀ x with h|h
  · exact .inr fun t => cannot_align d g₀ m me mf (vertical_image d g₀ h) (vertical_image d g₀ t)
  exact .inl h

theorem sum_skew (t : ProbeSum Q A) (u : A e f x) : SkewPoint Q e f o x := by
  have l := t.compatible (d.gap_unit g₀) ident (vertical_zero d g₀) (t.zero d.origin e).2 u
  have r := t.compatible (d.gap_high g₀) (d.gap_axis g₀) ident (t.zero d.origin f).1 u
  exact ⟨fun z => axis_live d g₀ (link z (flip l)),fun z => upright_live d g₀ (link z (flip r))⟩

#print axioms SkewPoint
#print axioms axis_live
#print axioms vertical_zero
#print axioms upright_live
#print axioms vertical_image
#print axioms image_pair
#print axioms cannot_align
#print axioms split_reading
#print axioms bridge_visible
#print axioms sum_skew
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
