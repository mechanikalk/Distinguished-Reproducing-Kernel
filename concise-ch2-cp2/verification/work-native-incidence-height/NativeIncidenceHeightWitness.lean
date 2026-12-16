import NativeIncidenceHeightPairs

/-! The first and fourth powers realize diagonal readings on opposite sides of
the cubic. Each is a source on the given incidence and fails exact return. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Radial Plus Times)
open Projective (Mark)

variable {X : Type} {Q : X → X → Prop} {e f o h j k a b t : X}

theorem first_witness (d : DualTests Q e f o) (two : Plus Q e f e e h) :
    let K := AtIndex Q e f o e
    OrbitSource K e f o ∧ Equivalent Q (Links K) ∧ (∀ z, K e e z ↔ z=h) ∧ ¬ ReturnsAt K e f o := by
  have p := d.1.geometry.spine
  have ops := Seed.moves p.incidence p.moves
  have re : Radial Q e e := .inl rfl
  have step := (p.incidence.projective_plus p.moves _ _ _).mpr
    (ops.commute p.origin (ops.plus_zero re p.origin))
  have first : SuccessorPoint Q e e := ⟨o,Mark.zero p.origin,step⟩
  have g := at_index d first
  have init : Projective.exponent Q e h o e := ⟨two.1,.zero p.origin⟩
  have val : Projective.exponent Q e h e h :=
    ⟨two.1,init.2.next step ((p.incidence.projective_times p.moves _ _ _).mpr (p.unit_left two.1))⟩
  have hit := (degree_diagonal p g.near.anchor g.near.abelian two first h).mpr val
  obtain ⟨s,eq,no⟩ := first_power_source d
  exact ⟨s,eq,fun z => ⟨fun hz => g.power_single e e z h hz hit,fun r => r.symm ▸ hit⟩,no⟩

theorem fourth_witness (d : DualTests Q e f o) (two : Plus Q e f e e h)
    (three : Plus Q e f h e j) (four : Plus Q e f j e k)
    (sq : Times Q e f h h a) (cu : Times Q e f a h b) (pow : Times Q e f b h t) :
    let K := AtIndex Q e f o k
    OrbitSource K e f o ∧ Equivalent Q (Links K) ∧ (∀ z, K e e z ↔ z=t) ∧ ¬ ReturnsAt K e f o := by
  have p := d.1.geometry.spine
  have anc := d.1.geometry.anchor
  have c : Abelian Q e f := (dilation_abelian p anc).mp d.2
  have cube : Projective.exponent Q e h j b :=
    (end_width p anc c two ((end_iff p anc c two sq cu).mpr rfl)).mpr three
  have step := (p.incidence.projective_plus p.moves _ _ _).mpr four
  have fourth : SuccessorPoint Q e k := ⟨j,cube.2.mark,step⟩
  have val : Projective.exponent Q e h k t :=
    ⟨two.1,cube.2.next step ((p.incidence.projective_times p.moves _ _ _).mpr pow)⟩
  have hit := (degree_diagonal p anc c two fourth t).mpr val
  obtain ⟨s,eq⟩ := power_source d fourth
  refine ⟨s,eq,fun z => ⟨fun hz => (at_index d fourth).power_single e e z t hz hit,
    fun r => r.symm ▸ hit⟩,?_⟩
  intro r
  exact adjacent_distinct p four (p.incidence.single p.moves three ((power_return_iff d fourth two).mp r))

#print axioms first_witness
#print axioms fourth_witness
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
