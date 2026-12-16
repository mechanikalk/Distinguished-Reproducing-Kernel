import NativeShearCollapse

/-! Allow every label on the collapsed pair. The origin row and origin-labelled cells are unchanged, but disjointness fails. -/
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


def Padded (Q : X → X → Prop) (e f o x y z : X) :=
  GeneratedPair Q e f x y z ∨ (x=o ∧ y=o)

theorem padded_sum (p : Spine Q e f o) (rx : Radial Q e x)
    (g : IntrinsicSum Q x o u) : u=x := by
  obtain ⟨_,h,t⟩ := g
  obtain ⟨_,_,gu⟩ := p.cover u
  have ro := zero_axis (e:=e) p.origin
  obtain ⟨s,r⟩ := p.incidence.sum_coords p.moves h (p.row_zero rx) (p.row_zero ro) gu t
  have m := Seed.moves p.incidence p.moves
  obtain rfl := p.incidence.single p.moves s (m.plus_zero rx p.origin)
  obtain rfl := p.incidence.single p.moves r (m.plus_zero ro p.origin)
  exact p.incidence.strip _ _ _ p.origin gu

theorem padded_scale (p : Spine Q e f o) (g : ProjectiveScale Q e a o u) : u=o :=
  p.incidence.rays.single (scaled_value p (zero_axis p.origin) g) (p.times_zero_right g.1)

theorem padded_along (p : Spine Q e f o) (g : AlongColumn Q e o o u) : u=o := by
  obtain ⟨_,_,sc,s⟩ := g
  obtain rfl := padded_scale p sc
  exact padded_sum p (zero_axis p.origin) s

theorem padded_stable (p : Spine Q e f o) : StablePair Q e f (Padded Q e f o) := by
  have a := generated_stable Q e f
  refine ⟨.inl a.seed,?_,?_,?_,?_⟩
  · rintro _ _ _ _ _ _ (g|⟨rfl,rfl⟩) h k
    · exact .inl (a.first g h k)
    · exact .inr ⟨padded_scale p h,rfl⟩
  · rintro _ _ _ _ _ _ (g|⟨rfl,rfl⟩) h k
    · exact .inl (a.second g h k)
    · exact .inr ⟨rfl,padded_scale p h⟩
  · rintro _ _ _ _ (g|⟨rfl,rfl⟩) h
    · exact .inl (a.left g h)
    · exact .inr ⟨padded_along p h,rfl⟩
  · rintro _ _ _ _ (g|⟨rfl,rfl⟩) h
    · exact .inl (a.right g h)
    · exact .inr ⟨rfl,padded_along p h⟩

theorem padded_relay (p : Spine Q e f o) (rx : Radial Q e x)
    (r : Relay Q e o y x z) : z=x := by
  obtain ⟨_,_,_,v,_,s,_,h,d⟩ := (relay_iff p).mp r
  obtain rfl := (padded_scale p v).symm
  obtain rfl := (padded_sum p rx s).symm
  obtain ⟨_,_,_,only⟩ := form_value p true o y
  obtain rfl := (only _ h).trans (only _ (p.origin_form y)).symm
  exact p.incidence.rays.single (scaled_value p rx d) (p.unit_left rx)

theorem padded_origin (p : Spine Q e f o) :
    ValueFrom Q e f (Padded Q e f o) o y z ↔ Recorded Q e f o y z := by
  refine ⟨?_,included_value p (padded_stable p) _ _ _⟩
  rintro ⟨_,u,v,r,t,g|⟨rfl,rfl⟩⟩
  · exact ⟨u,v,r,t,g⟩
  · exact (p.unit (padded_relay p (.inl rfl) r ▸ p.origin)).elim

theorem padded_zero (p : Spine Q e f o) :
    ValueFrom Q e f (Padded Q e f o) x y o ↔ Recorded Q e f x y o := by
  refine ⟨?_,included_value p (padded_stable p) _ _ _⟩
  rintro ⟨_,u,v,r,t,g|⟨rfl,rfl⟩⟩
  · exact ⟨u,v,r,t,g⟩
  · exact ⟨_,_,r,t,seed_zero p⟩

theorem padded_value (s : Start Q e f o) :
    ValueFrom Q e f (Padded Q e f o) x y z ↔
      Recorded Q e f x y z ∨ (Radial Q e z ∧ Recorded Q e f x y o) := by
  have p := s.1.spine
  constructor
  · rintro ⟨rz,u,v,r,t,g|⟨rfl,rfl⟩⟩
    · exact .inl ⟨u,v,r,t,g⟩
    · exact .inr ⟨rz,_,_,r,t,seed_zero p⟩
  · rintro (g|⟨rz,b⟩)
    · exact included_value p (padded_stable p) _ _ _ g
    · have h := recorded_vanish s b
      exact ⟨rz,o,o,(relay_iff p).mpr (tangent_collapse p h e),
        (relay_iff p).mpr (tangent_collapse p h f),.inr ⟨rfl,rfl⟩⟩

theorem padded_counterexample (s : Start Q e f o) :
    FeedsBack Q e o (ValueFrom Q e f (Padded Q e f o)) ∧
    ¬ Separates Q e o (ValueFrom Q e f (Padded Q e f o)) ∧
    ¬ Agree (ValueFrom Q e f (Padded Q e f o)) (Recorded Q e f) := by
  have p := s.1.spine
  have incl := included_value p (padded_stable p)
  obtain ⟨a,ra,_,g⟩ := origin_probe p
  have extra := (padded_value (z:=e) s).mpr (.inr ⟨.inl rfl,g⟩)
  refine ⟨fun a z r k row => table_feedback (recorded_table s) a z r
    ((padded_zero p).mp k) (fun y => (padded_origin p).mp (row y)),?_,?_⟩
  · intro sep
    have row := seed_row p (generated_stable Q e f).seed
    exact (sep a e ra (incl _ _ _ g) (fun y => incl _ _ _ (row y))).2 extra
  · intro agree
    obtain ⟨_,_,l,r,t⟩ := (agree a e e).mp extra
    have b := recorded_vanish s g
    obtain rfl := (relay_vanish p b l).symm
    obtain rfl := (relay_vanish p b r).symm
    obtain ⟨_,_,_,only⟩ := generated_value p s.2.1 o o
    exact p.unit (((only _ (seed_zero p)).trans (only _ t).symm) ▸ p.origin)

#print axioms Padded
#print axioms padded_sum
#print axioms padded_scale
#print axioms padded_along
#print axioms padded_stable
#print axioms padded_relay
#print axioms padded_origin
#print axioms padded_zero
#print axioms padded_value
#print axioms padded_counterexample
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
