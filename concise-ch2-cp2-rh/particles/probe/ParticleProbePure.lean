import ParticleCovarianceReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ : X → X → X → Prop}
variable {e o f r t : X}
variable {F' G' : X → X → Prop}

/-- Either frame row being blank is exactly the test for the
    outer product on the other label. The other row itself supplies
    the unique quadratic, even if both rows are blank. -/
theorem particle_probe_pure (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (pf : PowerSpace Q e o K e F') (pg : PowerSpace Q e o K e G')
    (wf : AxisWeight Q e o K L o F') (wg : AxisWeight Q e o K L e G')
    (coupled : Coupling Q e o t K Φ) :
    ((∀ y, Φ f y o) ↔
      ∃ H', PowerSpace Q e o K r H' ∧ (∀ x, Equivalent (Φ x) (OuterReading Q e o F' H' x)) ∧
        ∀ J', PowerSpace Q e o K r J' →
          (∀ x, Equivalent (Φ x) (OuterReading Q e o F' J' x)) → Equivalent H' J') ∧
    ((∀ y, Φ e y o) ↔
      ∃ H', PowerSpace Q e o K r H' ∧ (∀ x, Equivalent (Φ x) (OuterReading Q e o G' H' x)) ∧
        ∀ J', PowerSpace Q e o K r J' →
          (∀ x, Equivalent (Φ x) (OuterReading Q e o G' J' x)) → Equivalent H' J') := by
  have rows := ((select Φ).mp coupled).2
  have test (u v i : X) (D' : X → X → Prop) (pd : PowerSpace Q e o K e D')
      (du : D' u e) (dv : D' v o) (wd : AxisWeight Q e o K L i D')
      (recover : ∀ Ψ, Coupling Q e o t K Ψ → Equivalent (Φ u) (Ψ u) →
        Equivalent (Φ v) (Ψ v) → ∀ x, Equivalent (Φ x) (Ψ x)) :
      (∀ y, Φ v y o) ↔
        ∃ H', PowerSpace Q e o K r H' ∧ (∀ x, Equivalent (Φ x) (OuterReading Q e o D' H' x)) ∧
          ∀ J', PowerSpace Q e o K r J' →
            (∀ x, Equivalent (Φ x) (OuterReading Q e o D' J' x)) → Equivalent H' J' := by
    have blank : ∀ H', PowerSpace Q e o K r H' → ∀ y, OuterReading Q e o D' H' v y o := by
      intro H' ph y
      obtain ⟨b,hb⟩ := (particle_span w kc two three ph.1 y).1
      exact ⟨o,b,dv,hb,am_zero_left⟩
    constructor
    · intro zero
      obtain ⟨outer,_,read⟩ := particle_coupling_outer w kc lp two three select pd du wd (rows u)
      refine ⟨Φ u,rows u,recover _ outer (fun y z => (read y z).symm) ?_,?_⟩
      · intro y z
        have hit := blank (Φ u) (rows u) y
        exact ⟨fun vz => particle_section_rows w kc (outer.2.1 v) hit
            (particle_section_single w kc two three (coupled.2.1 v) (zero y) vz),
          fun vz => particle_section_rows w kc (coupled.2.1 v) (zero y)
            (particle_section_single w kc two three (outer.2.1 v) hit vz)⟩
      intro J' pj agree y z
      have readJ := (particle_coupling_outer w kc lp two three select pd du wd pj).2.2
      exact (agree u y z).trans (readJ y z)
    rintro ⟨H',ph,agree,_⟩ y
    exact (agree v y o).mpr (blank H' ph y)
  have basis := particle_primitive_basis w
  have fe := (first e e).mpr basis.2.1
  have fo := (first f o).mpr (ap_swap w basis.2.2.2 am_star_zero)
  have ge := (second f e).mpr basis.2.2.1
  have go := (second e o).mpr basis.2.2.2
  refine ⟨test e f o F' pf fe fo wf ?_,test f e e G' pg ge go wg ?_⟩
  · exact fun _ other ea fb => particle_coupling_unique w kc two three select coupled other ea fb
  exact fun _ other fb ea => particle_coupling_unique w kc two three select coupled other ea fb

#print axioms particle_probe_pure
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
