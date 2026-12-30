import RHReadingMatch

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q H G : X → X → Prop} {e a b c x y u v : X}

/-- Testing the transposed cells amounts to testing their originals
    with the inverse partner. -/
theorem raw_transpose (sym : ∀ x y, Q x y → Q y x) (m : Contact.Match Q x y u v) :
    Contact.Match Q y x v u := by
  intro A B p i j yi vj
  obtain ⟨s,sx⟩ := p.2.1.2.1 x
  obtain ⟨t,tu⟩ := p.2.1.2.1 u
  have inv := repeat_paired.mpr (rb_shift_back (sc_swap sym (repeat_paired.mp p)))
  have test := m _ _ inv s t sx tu
  have row : Q y s ↔ Q v t :=
    ⟨fun h => sym _ _ (test.mp (sym _ _ h)),fun h => sym _ _ (test.mpr (sym _ _ h))⟩
  exact (p.2.2 yi sx).symm.trans (row.trans (p.2.2 vj tu))

/-- Pull both second arguments back through the same partner.
    The first arguments remain available for every paired test. -/
theorem raw_second (m : Contact.Match Q x y u v) (p : sc_pair Q H G)
    (by' : G b y) (cv : G c v) : Contact.Match Q x b u c := by
  intro A B r i j xi uj
  obtain ⟨s,is'⟩ := p.1.1 i
  obtain ⟨t,jt⟩ := p.1.1 j
  have q := repeat_paired.mpr (sc_join (repeat_paired.mp r) p)
  have test := m _ _ q s t ⟨i,xi,is'⟩ ⟨j,uj,jt⟩
  exact (p.2.2 is' by').trans (test.trans (p.2.2 jt cv).symm)

/-- The opposite readings determine one another at the reference.
    Transposing the final comparison gives a reading of (a,e). -/
theorem raw_axis_match (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (ea : Contact.A Q e a) :
    Origin Q a ∨ ∃ z, Contact.A Q e z ∧ Contact.Match Q a e e z := by
  rcases run a ea with zero|⟨x,y,u,v,eu,ev,xy,yx,read,hit⟩
  · exact .inl zero
  obtain ⟨H,G,p,_,ve⟩ := repeat_legs sym loop eu ev xy yx hit
  obtain ⟨z,zv⟩ := p.2.1.2.1 v
  have ez := frame_direction.mpr ((p.2.1.2.2 zv e).mpr (frame_direction.mp ev))
  have ue := raw_chain (raw_transpose sym (raw_flip xy)) yx
  exact .inr ⟨z,ez,raw_chain (raw_transpose sym read) (raw_second ue p ve zv)⟩

/-- Reproduction supplies readings for every pair on the reference
    direction, even when one or both rows are blank. -/
theorem raw_axis_total (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (ea : Contact.A Q e a) (eb : Contact.A Q e b) :
    ∃ z, RawRead Q e a b z := by
  rcases raw_axis_match sym loop run ea with zero|⟨z,ez,m⟩
  · refine ⟨a,ea,?_,.inl zero⟩
    intro A B p i j ai _
    have blank := (sc_origin (repeat_paired.mp p) ai).mp zero
    exact ⟨fun h => (blank b h).elim,fun h => (zero j (sym _ _ h)).elim⟩
  rcases contact_reach sym loop run (frame_direction.mp eb) with zero|⟨H,G,p,hb⟩
  · refine ⟨b,eb,?_,.inl zero⟩
    intro A B q i j _ _
    exact ⟨fun h => (zero i (sym _ _ h)).elim,fun h => (zero j (sym _ _ h)).elim⟩
  have q := rb_shift_back (sc_swap sym p)
  obtain ⟨c,cz⟩ := q.2.1.2.1 z
  have ec := frame_direction.mpr ((q.2.1.2.2 cz e).mpr (frame_direction.mp ez))
  exact ⟨c,raw_of_match sym loop run ec (raw_second m q hb cz)⟩

#print axioms raw_transpose
#print axioms raw_second
#print axioms raw_axis_match
#print axioms raw_axis_total
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
