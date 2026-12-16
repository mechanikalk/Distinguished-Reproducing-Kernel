import NativePencilOrbitTorsion

/-! At a corner probe the two marks have the same reading. If the
unit doubled to the origin, their sum would be a corner silent for
its own probe, which is excluded by the axial orbit test. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine
open Seed
open NativeIncidencePlane (Origin Same Corner Opposite)
variable {X : Type} {Q : X → X → Prop} {e f o k z : X}
variable (p : Spine Q e f o)
include p

theorem own_probe (nk : ¬ Origin Q k) : ¬ Same Q k o k := by
  intro h
  obtain ⟨_,a,g,ka,ra⟩ := p.orbits.transitive k
  have na := fun hz => nk ((g.origin ka).mpr hz)
  have silent := (p.change ra na _ _).mp (g.same ka (p.bridge_pin g) ka h)
  exact na ((p.silent ra silent).symm ▸ p.origin)

theorem not_two : ¬ Opposite Q e f e e := by
  rintro ⟨u,hu,add⟩
  obtain rfl := p.pin hu
  obtain ⟨_,_,_,_,s,ee⟩ := (p.incidence.projective_plus p.moves _ _ _).mpr add
  obtain ⟨k,ef⟩ := s.total e f
  have ck : Corner Q e f k :=
    ⟨s.compatible p.unit ident p.high (s.zero p.origin e).2 ef,
     s.compatible p.upright ((p.low _).mp (.inl rfl)) ident (s.zero p.origin f).1 ef⟩
  obtain ⟨nk,same,_⟩ := p.diagonal ck
  exact p.own_probe nk (s.compatible nk ident same ee ef)

theorem double_zero (h : Opposite Q e f z z) : Origin Q z :=
  p.no_double_zero p.not_two h

#print axioms own_probe
#print axioms not_two
#print axioms double_zero
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine
