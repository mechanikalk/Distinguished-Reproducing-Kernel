import ParticleOrbitTests

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P F' G' H' : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f r t : X}

/-- A joint table action carries both the frame and the blank
    readings. A live common multiplier reflects blankness as well. -/
theorem particle_orbit_zeros (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sg : SectionSpan Q e o (fun _ => True) K G')
    (move : SharedRay Q e o K L F' G') :
    FrameZeros Q e o F' ↔ FrameZeros Q e o G' := by
  obtain ⟨R',a,kr,_,live,gain⟩ := move
  have blank : ∀ x y, R' x y → (F' x o ↔ G' y o) := by
    intro x y xy
    constructor
    · intro fx
      obtain ⟨v,gy⟩ := (particle_span w kc two three sg y).1
      exact particle_section_rows w kc sg gy ((am_zero w (gain x y o v xy fx gy)).mpr (.inr am_refl))
    intro gy
    obtain ⟨u,fx⟩ := (particle_span w kc two three sf x).1
    exact particle_section_rows w kc sf fx
      (((am_zero w (gain x y u o xy fx gy)).mp am_refl).resolve_left live)
  have frame : ∀ x y u v, R' x u → R' y v →
      (PlaneFrame Q e o e x y ↔ PlaneFrame Q e o e u v) := by
    intro x y u v xu yv
    have xx := particle_primitive_move w kc lp kr xu x u xu e
    have yy := particle_primitive_move w kc lp kr yv y v yv e
    have xy := particle_primitive_move w kc lp kr yv x u xu o
    exact ⟨fun b => ⟨b.1,xx.mp b.2.1,yy.mp b.2.2.1,xy.mp b.2.2.2⟩,
      fun b => ⟨b.1,xx.mpr b.2.1,yy.mpr b.2.2.1,xy.mpr b.2.2.2⟩⟩
  constructor
  · rintro ⟨x,y,basis,fx,fy⟩
    obtain ⟨u,xu⟩ := kr.total x
    obtain ⟨v,yv⟩ := kr.total y
    exact ⟨u,v,(frame x y u v xu yv).mp basis,(blank x u xu).mp fx,(blank y v yv).mp fy⟩
  rintro ⟨u,v,basis,gu,gv⟩
  obtain ⟨x,xu⟩ := kr.onto u
  obtain ⟨y,yv⟩ := kr.onto v
  exact ⟨x,y,(frame x y u v xu yv).mpr basis,(blank x u xu).mpr gu,(blank y v yv).mpr gv⟩

/-- A resolving coordinate cannot vanish on a full frame.
    The two comparisons would force its unit label to be the origin. -/
theorem particle_orbit_axis (w : rw_marked Q e o f M D₀ P)
    (pair : PairResolution Q e o F' G') : ¬ FrameZeros Q e o F' := by
  obtain ⟨x,_,labels,first,_⟩ := (particle_resolution_labels w
    (K:=ac_compact Q e o) (L:=ac_partner Q e o) (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl)).mp pair
  rintro ⟨u,v,basis,fu,fv⟩
  have xu := ap_swap w ((first u o).mp fu) am_star_zero
  have xv := ap_swap w ((first v o).mp fv) am_star_zero
  have xo := frame_separates w basis xu (ap_zero w u) xv (ap_zero w v)
  exact labels.1 ((ah_anisotropic w labels.2.1).mpr xo)

/-- The blank locus of an actual product is the union of the blank
    loci of its two factors, for all representatives of a point. -/
theorem particle_orbit_product_zero (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sg : SectionSpan Q e o (fun _ => True) K G')
    (sh : SectionSpan Q e o (fun _ => True) K H')
    (prod : SectionProduct Q e o F' G' H') (x : X) :
    H' x o ↔ F' x o ∨ G' x o := by
  obtain ⟨a,fa⟩ := (particle_span w kc two three sf x).1
  obtain ⟨b,gb⟩ := (particle_span w kc two three sg x).1
  obtain ⟨c,hc⟩ := (particle_span w kc two three sh x).1
  constructor
  · intro ho
    rcases (am_zero w (prod x a b o fa gb ho)).mp am_refl with ao|bo
    · exact .inl (particle_section_rows w kc sf fa ao)
    exact .inr (particle_section_rows w kc sg gb bo)
  rintro (fo | go)
  · exact particle_section_rows w kc sh hc ((am_zero w (prod x o b c fo gb hc)).mpr (.inl am_refl))
  exact particle_section_rows w kc sh hc ((am_zero w (prod x a o c fa go hc)).mpr (.inr am_refl))

#print axioms particle_orbit_zeros
#print axioms particle_orbit_axis
#print axioms particle_orbit_product_zero
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
