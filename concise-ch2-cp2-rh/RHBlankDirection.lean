import Directions

set_option autoImplicit false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

variable {X : Type} {Q R : X → X → Prop} {o : X}

/-- Point recovery by (4) and (5) is equivalent to interchanging
    a point with the blank in (5). This holds for any binary relation
    with a blank row, even without symmetry. -/
theorem blank_switch (zero : ∀ t, ¬ Q o t) :
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ↔
    ∀ k, Contact.Agree Q k o k ↔ Contact.Agree Q o k o := by
  have ko (k : X) : Contact.A Q k o := .inr fun ⟨t,_,ot⟩ => zero t ot
  have ok (k : X) : Contact.A Q o k := .inr fun ⟨t,ot,_⟩ => zero t ot
  constructor
  · intro point k
    exact ⟨fun same t _ => ((point k o).mpr ⟨ko k,same⟩ t).symm,
      fun same t _ => (same t (ok t)).symm⟩
  intro swap k x
  refine ⟨fun row => ⟨.inl row,fun t _ => row t⟩,?_⟩
  rintro ⟨row|apart,same⟩
  · exact row
  have test : Contact.Agree Q k o k := fun t kt =>
    ⟨fun h => (zero t h).elim,fun h => (apart ⟨t,h,(same t kt).mpr h⟩).elim⟩
  have blank : ∀ t, ¬ Q k t := fun t h => zero t (((swap k).mp test t (ok t)).mp h)
  exact fun t => same t (.inr fun ⟨u,ku,_⟩ => blank u ku)

/-- Any common-output test is symmetric in its two inputs. It is
    enough that it represents (5) on the two orders involving o.
    No diagonal or totality condition on R is needed. -/
theorem blank_recognize (zero : ∀ t, ¬ Q o t)
    (toBlank : ∀ k, Contact.Agree Q k o k → ∃ u, R o u ∧ R k u)
    (fromBlank : ∀ k, (∃ u, R k u ∧ R o u) → Contact.Agree Q o k o) :
    ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k := by
  apply (blank_switch zero).mpr
  intro k
  constructor
  · intro same
    obtain ⟨u,ou,ku⟩ := toBlank k same
    exact fromBlank k ⟨u,ku,ou⟩
  exact fun same t _ => (same t (.inr fun ⟨u,ou,_⟩ => zero u ou)).symm

#print axioms blank_switch
#print axioms blank_recognize
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
