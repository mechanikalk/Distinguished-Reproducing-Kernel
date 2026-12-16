import NativeProjectiveBalanceOrbit

/-! The result need only reproduce the axis as one orbit away from the origin. Either projective metric graph on the original incidence plane then computes all seven operations. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance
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

theorem stable_orbit (d : Frame K e f o) :
    Stable K e f o ↔ Reflects K e f o ∧ Orbit (Walk K e f o) e o := by
  refine ⟨fun h => ⟨h.2.1,h.fixed.1.orbit⟩,?_⟩
  rintro ⟨r,b⟩
  have g := (reflects_iff d).mp r
  refine ⟨d,r,?_⟩
  intro a ra na
  obtain ⟨M,N,h,m⟩ := ((b a).mp ra).resolve_left na
  refine ⟨M,N,h,m,?_⟩
  intro u t
  have ru := (b u).mpr (.inr ⟨M,N,h,t⟩)
  have ne := fun he => d.unit ((g.origin e).mpr he)
  exact d.distinguish _ _ ((g.radial _ _).mpr ra) (d.bottom ((g.radial _ _).mpr ru))
    ((g.same _ _ _).mpr ((h.rows.compare ne m t).mp ident))

theorem stable_exists (d : Frame K e f o) :
    Stable K e f o ↔ ∃ L, Fixed L e f o ∧ Equivalent (KernelEdges K) (KernelEdges L) := by
  refine ⟨fun h => ⟨_,h.fixed,h.edges⟩,?_⟩
  rintro ⟨L,l,g⟩
  have w := frame_scan d g l
  have k : Agree L (Dual (KernelEdges L) e true) :=
    (pencil_data_iff.mpr (fixed_datum.mp l)).agree
  have a : Agree (Walk K e f o) (Dual (KernelEdges L) e true) :=
    fun x y z => (w x y z).trans (k x y z)
  have b := regenerate l.1.spine l.admits.anchor (fixed_iff.mp l).commutative a
    (L:=Dual (KernelEdges L) e false) (fun _ _ _ => Iff.rfl)
  exact (stable_iff d).mpr ⟨fun x y => (g x y).trans (w.edges x y).symm,
    fixed_datum.mpr b.1⟩

theorem Stable.unique (h : Stable K e f o) (l : Fixed L e f o)
    (g : Equivalent (KernelEdges K) (KernelEdges L)) : Agree (Walk K e f o) L :=
  frame_scan h.1 g l

theorem Stable.arithmetic (h : Stable K e f o) (v : Projected K e f o A) :
    Calculates K e f o A ∧ Agree (Walk K e f o) (Reconstitute A) ∧
      (∀ x y q t, Flow.Rebuild A x y q t ↔ Ratios K e f o x y q t) ∧
      (Agree K (Reconstitute A) ↔ Fixed K e f o) := by
  have l := h.fixed
  have u := (h.1.same_projections l.1 h.edges).mp v
  obtain ⟨_,_,c,_,b,j⟩ := motion_arithmetic (fixed_iff.mp l).synchronized u
  have a := j.mpr (rebuilds_iff.mpr (fixed_datum.mp l))
  exact ⟨h.1.same_calculations l.1 h.edges c,a,
    fun x y q t => (b x y q t).trans (h.1.same_ratios l.1 h.edges x y q t).symm,
    fun g => ⟨h.1,fun x y z => (g x y z).trans (a x y z).symm⟩,
    fun d x y z => (d.2 x y z).trans (a x y z)⟩

theorem Stable.measurements (h : Stable K e f o) (x y : X) :
    ∃ q t, Ratios K e f o x y q t ∧ ShiftBy (KernelEdges K) e f o t q e ∧
      ∀ u v, Ratios K e f o x y u v → u=q ∧ v=t := by
  have p := h.1.spine
  have a := reflecting_anchor h.1 h.2.1
  obtain ⟨q,t,g,one⟩ := metric_value p a x y
  have r := (frame_ratios h.1 a x y q t).mpr g
  refine ⟨_,_,r,?_,fun _ _ k => one _ _ ((frame_ratios h.1 a _ _ _ _).mp k)⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,s⟩ := r
  exact s

theorem Stable.both (h : Stable K e f o) :
    Calculates K e f o (Projective.quadrance (KernelEdges K) e true) ∧
    Calculates K e f o (Projective.spread (KernelEdges K) e true) := by
  have m := frame_ratios h.1 (reflecting_anchor h.1 h.2.1)
  exact ⟨(h.arithmetic (.inl fun x y q => exists_congr fun t => (m x y q t).symm)).1,
    (h.arithmetic (.inr fun x y t => exists_congr fun q => (m x y q t).symm)).1⟩

#print axioms stable_orbit
#print axioms stable_exists
#print axioms Stable.unique
#print axioms Stable.arithmetic
#print axioms Stable.measurements
#print axioms Stable.both
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance
