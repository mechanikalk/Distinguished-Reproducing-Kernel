import RHRereadSquare


set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}



/-- A local symmetry of missing contacts, only at columns touching
    the reference. It initially gives only a negative result. -/
theorem reread_missing (sym : ∀ x y, Q x y → Q y x)
    (quiet : ∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t)
    (et : Q e t) (kt : Q k t) (xi : Q x i) (kx : Contact.A Q k x) :
    ¬ (∀ j, Contact.A Q t j → ¬ Q x j) :=
  fun m => quiet t x i et xi m k (local_incidence kx) (sym _ _ kt)

/-- A contact shared with the reference rules out the absence of a
    paired comparison. Two applications of reciprocity suffice. -/
theorem reread_shared (sym : ∀ x y, Q x y → Q y x) (ee : Q e e)
    (run : Contact.Reproduce Q e) (quiet : ∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t)
    (kt : Q k t) (et : Q e t) (xi : Q x i) (kx : Contact.A Q k x) :
    ¬ ¬ (∃ H G, Contact.Paired Q H G ∧ H k x) := by
  intro none
  apply reread_missing sym quiet et kt xi kx
  intro j tj xj
  apply reread_missing sym quiet ee (sym _ _ et) (sym _ _ xj) tj
  intro b eb jb
  rcases contact_reach sym ee run (frame_direction.mp eb) with blank|⟨H,G,p,h⟩
  · exact blank j (sym _ _ jb)
  have q := repeat_paired.mpr p
  obtain ⟨u,ku⟩ := q.1.1 k
  have row := incidence_pin sym q h am_refl ku
    (show SharedContact Q e b k x from ⟨kx,t,j,et,kt,tj,sym _ _ jb,xj⟩)
  exact none ⟨_,_,reread_names q,u,ku,row⟩

theorem reread_dense (sym : ∀ x y, Q x y → Q y x) (ee : Q e e)
    (run : Contact.Reproduce Q e) (quiet : ∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t)
    (kt : Q k t) (xi : Q x i) (kx : Contact.A Q k x) :
    ¬ ¬ (∃ H G, Contact.Paired Q H G ∧ H k x) := by
  intro none
  have ek : Contact.A Q e k := .inr (by
    rintro ⟨j,ej,kj⟩
    exact reread_shared sym ee run quiet kj ej xi kx none)
  rcases contact_reach sym ee run (frame_direction.mp ek) with z|⟨_,_,p,h⟩
  · exact z t kt
  have ex := local_incidence (((repeat_paired.mpr p).1.2.2 h x).mpr (local_incidence kx))
  rcases contact_reach sym ee run (frame_direction.mp ex) with z|⟨_,_,q,g⟩
  · exact z i xi
  exact none ⟨_,_,repeat_paired.mpr (sc_join (rb_shift_back p) q),e,h,g⟩

/-- The report for a single cell gives a constructive case split.
    A blank contradicts density. A detected comparison supplies an
    actual witness. No stability principle for existence is needed. -/
theorem reread_orbit (cells : ∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) (quiet : ∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t) :
    ∀ k x t s, Q k t → Q x s → Contact.A Q k x →
      ∃ H G, Contact.Paired Q H G ∧ H k x := by
  obtain ⟨sym,ee,whole⟩ := self_return_iff.mp cells
  obtain ⟨run,total⟩ := (raw_whole sym ee).mp whole
  intro k x t s kt xs kx
  obtain ⟨a,r⟩ := total k s
  rcases r.2.2 with blank|⟨H,G,i,p,ki,is'⟩
  · apply False.elim
    apply reread_dense sym ee run quiet kt xs kx
    rintro ⟨H,G,p,kx'⟩
    obtain ⟨j,ej⟩ := p.1.1 e
    exact blank j (sym _ _ ((r.2.1 H G p x j kx' ej).mp xs))
  have dir := (p.1.2.2 ki x).mp (local_incidence kx)
  have row := ge_touch (frame_direction.mp dir) xs is'
  exact ⟨_,_,reread_names p,i,ki,am_rev row⟩

theorem reread_columns (orbit : ∀ k x t s, Q k t → Q x s → Contact.A Q k x →
      ∃ H G, Contact.Paired Q H G ∧ H k x) :
    ∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r := by
  intro x y t s xt ys gap
  obtain ⟨_,_,p,xy⟩ := orbit x y t s xt ys (.inr gap)
  obtain ⟨r,tr⟩ := p.2.1.1 t
  exact ⟨r,(p.2.2 xy tr).mp xt,fun l => (p.2.1.2.2 tr l).mp⟩

#print axioms reread_missing
#print axioms reread_shared
#print axioms reread_dense
#print axioms reread_orbit
#print axioms reread_columns
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
