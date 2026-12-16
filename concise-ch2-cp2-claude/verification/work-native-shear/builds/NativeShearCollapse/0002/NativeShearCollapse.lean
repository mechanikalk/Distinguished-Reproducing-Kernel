import NativeShearState

/-! At a collapsed pair any surplus nonzero reading could be moved to the unit. That would put a constant label in a cell already carrying the origin. -/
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

theorem ReturnsPair.replays (s : ReturnsPair Q e f o A)
    (d : MotionCore Q e f o) (m : ∃ M, Slide Q f M ∧ M o e) : Replays Q e f o := by
  have nx : ¬ Origin Q e := by
    intro he
    have silent (x : X) : Origin Q x := fun y q => d.active ⟨x,y,q⟩ he
    have incl : Subtable (Recorded Q e f) (ValueFrom Q e f A) := by
      rintro x y z ⟨u,v,g,h,t⟩
      exact ⟨zero_axis (silent z),u,v,g,h,t _ s.1⟩
    exact Replays.active ⟨d,m,s.2.feedback.restrict incl⟩ he
  have p := MotionSketch.spine ⟨d,m,nx⟩
  exact ⟨d,m,s.2.feedback.restrict (included_value p s.1)⟩

theorem ReturnsPair.zero (p : Spine Q e f o) (s : ReturnsPair Q e f o A)
    (rz : Radial Q e z) (v : A o o z) : z=o := by
  rcases p.split rz with hz|nz
  · exact p.pin hz
  obtain ⟨b,rb,_,_,inv,_⟩ := p.two_sided_inverse rz nz
  have sc := p.incidence.projective_scale p.moves
  have bo := p.times_zero_right rb
  have go := p.row_zero (zero_axis p.origin)
  have so := (sc b o o).mpr ⟨rb,_,_,_,_,go,bo,bo,go⟩
  have se := (sc b z e).mpr ⟨rb,_,_,_,_,p.row_zero rz,inv,bo,p.row_zero (.inl rfl)⟩
  have unit := s.1.first v so se
  obtain ⟨a,ra,n,g⟩ := origin_probe p
  have sub := included_value p s.1
  have row := seed_row p (generated_stable Q e f).seed
  have out := (s.2 a e ra (sub _ _ _ g) (fun y => sub _ _ _ (row y))).2
  have add := (p.incidence.projective_plus p.moves _ _ _).mp
    ⟨ra,.inl rfl,zero_axis p.origin,n⟩
  have h := p.unit_form ((Seed.moves p.incidence p.moves).commute p.origin add)
  exact (out ⟨.inl rfl,o,o,(relay_iff p).mpr (tangent_collapse p h e),
    (relay_iff p).mpr (tangent_collapse p h f),unit⟩).elim

theorem value_forced (s : Start Q e f o) (h : ReturnsPair Q e f o A) :
    Agree (ValueFrom Q e f A) (Recorded Q e f) := by
  have p := s.1.spine
  intro x y z
  refine ⟨?_,included_value p h.1 x y z⟩
  rintro ⟨rz,u,v,l,r,t⟩
  obtain ⟨k,g⟩ := generated_total p u v
  have krow := seed_radial p g
  rcases p.split krow with hk|nk
  · obtain rfl := p.pin hk
    have b := recorded_vanish s ⟨u,v,l,r,g⟩
    obtain rfl := relay_vanish p b l
    obtain rfl := relay_vanish p b r
    exact (h.zero p rz t).symm ▸ recorded_zero p b
  have eq := propagate p h.1 (returned_seed p h) g nk krow rz (g _ h.1) t
  exact ⟨u,v,l,r,eq ▸ g⟩

#print axioms ReturnsPair.replays
#print axioms ReturnsPair.zero
#print axioms value_forced
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
