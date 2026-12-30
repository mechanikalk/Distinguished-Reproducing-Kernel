import RRView

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}

variable {U T R : X → X → Prop}

/-- The middle view returns the entire original relation. There is
    no specified cell, unit, index, inverse or weight in this condition. -/
def RRNeutral (Q U T : X → X → Prop) : Prop :=
  ∀ x y, ReadThrough Q U (ReadThrough Q T U) x y ↔ Q x y

/-- Apply the second return first to the input, then to the output.
    The middle test of the first return is the witness of the second. -/
def RRTwice (Q : X → X → Prop) (e n h : X) : Prop :=
  ∃ U T, SameViews Q U ∧ RRReads Q e n U ∧ SameViews Q T ∧
    RRNeutral Q U T ∧ RRReads Q e h T

/-- At a live scalar the empty alternative cannot reproduce the input.
    To rule it out, use any visible scalar column of the input row. -/
theorem rr_input_view (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a)))
    (ee : Q e e) (axis : Contact.A Q e n) (hit : ∃ a, Q n a) :
    (∃ U, SameViews Q U ∧ RRReads Q e n U) ∧
    ∀ U, (SameViews Q U ∨ ∀ i j, ¬ U i j) → RRReads Q e n U → SameViews Q U := by
  obtain ⟨⟨_,bare,ret⟩,_⟩ := polar_local given
  obtain ⟨R,r,er,_⟩ := pencil_transport bare ret ee axis hit
  obtain ⟨a,ea,ra⟩ := overlap_hit (bare_symmetric bare) ee r
  have live : ∀ U, (SameViews Q U ∨ ∀ i j, ¬ U i j) → RRReads Q e n U → SameViews Q U := by
    intro U ok read
    rcases ok with u | blank
    · exact u
    obtain ⟨_,_,j,_,ja⟩ := (read.2 Q (views_self Q) a ea).mp ((er a).mp ra)
    exact (blank j a ja).elim
  obtain ⟨U,u,read⟩ := given.2.2 e n ee axis
  exact ⟨⟨U,live U u ⟨axis,read⟩,axis,read⟩,live⟩

/-- Running all required tests permutes the admissible views.
    Equality of views here is pointwise equivalence of entries. -/
def RRSweep (Q U : X → X → Prop) : Prop :=
  ∀ R, SameViews Q R → ∃ T, SameViews Q T ∧
    (∀ x y, ReadThrough Q U (ReadThrough Q T U) x y ↔ R x y) ∧
    ∀ V, SameViews Q V → (∀ x y, ReadThrough Q U (ReadThrough Q V U) x y ↔ R x y) →
      ∀ x y, V x y ↔ T x y

/-- No arithmetic input or preferred output cell occurs here.
    For any target R, compose R with the inverse of the repeated view. -/
theorem rr_sweep (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a)))
    (u : SameViews Q U) : RRSweep Q U := by
  obtain ⟨⟨entry,bare,ret⟩,_⟩ := polar_local given
  have sym := bare_symmetric bare
  have live := overlap_uniform_of_entry sym ret
  let A := ReadThrough Q U U
  have a : SameViews Q A := views_product sym u u
  have middle : ∀ V, SameViews Q V → ∀ x y,
      ReadThrough Q U (ReadThrough Q V U) x y ↔ ReadThrough Q V A x y :=
    fun _ v x y => (overlap_commute live bare u (views_product sym v u) x y).trans
      (views_associate v u u sym x y)
  obtain ⟨B,b,_,inv⟩ := views_inverse sym a
  intro R r
  let T := ReadThrough Q R B
  have t : SameViews Q T := views_product sym r b
  have out : ∀ x y, ReadThrough Q U (ReadThrough Q T U) x y ↔ R x y := by
    intro x y
    obtain ⟨i,xi⟩ := (views_paired sym r).1.1 x
    exact (middle T t x y).trans ((views_associate r b a sym x y).trans
      ((views_through (views_product sym b a) xi).trans ((inv i y).trans (xi y).symm)))
  refine ⟨T,t,out,?_⟩
  intro V v other
  obtain ⟨z,_,zz,_⟩ := bare_unit bare entry
  obtain ⟨y,_,zy⟩ := overlap_hit sym zz r
  obtain ⟨i,zi⟩ := (views_paired sym a).1.1 z
  have cell : ∀ W, SameViews Q W → ReadThrough Q U (ReadThrough Q W U) z y → W i y :=
    fun W s yes => (views_through s zi).mp
      ((overlap_commute live bare s a z y).mp ((middle W s z y).mp yes))
  exact pencil_cell_unique bare ret v t (cell V v ((other z y).mpr zy))
    (cell T t ((out z y).mpr zy))

/-- The original contact is equivalent to recovering the entire relation.
    Use just the unit column in the forward test, then equality of views
    sharing a positive entry extends this to every row and column. -/
theorem rr_neutral_iff (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a)))
    (ee : Q e e) (u : SameViews Q U) (read : RRReads Q e n U) (t : SameViews Q T) :
    RRNeutral Q U T ↔ T n e := by
  obtain ⟨⟨_,bare,ret⟩,_⟩ := polar_local given
  have sym := bare_symmetric bare
  have eq := read.2 T t e (.inl (fun _ => Iff.rfl))
  exact ⟨fun back => eq.mpr ((back e e).mpr ee),
    fun hit => pencil_cell_unique bare ret (views_product sym u (views_product sym t u))
      (views_self Q) (eq.mp hit) ee⟩

/-- This conclusion needs only a live scalar, with no positivity,
    orientation or arithmetic order assumption. -/
def RRContact (Q : X → X → Prop) (e n : X) : Prop :=
  (∃ U, SameViews Q U ∧ RRReads Q e n U) ∧
  (∀ U, (SameViews Q U ∨ ∀ i j, ¬ U i j) → RRReads Q e n U → SameViews Q U) ∧
  (∀ U, SameViews Q U → RRSweep Q U) ∧
  ∃ T, SameViews Q T ∧ T n e ∧
    (∀ U, SameViews Q U → RRReads Q e n U → RRNeutral Q U T) ∧
    (∀ U R, SameViews Q U → RRReads Q e n U → SameViews Q R →
        (RRNeutral Q U R ↔ R n e) ∧ (R n e ↔ ∀ x y, R x y ↔ T x y)) ∧
    ∀ h, RRTwice Q e n h ↔ RRRaw Q e n h

theorem rr_contact (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a)))
    (ee : Q e e) (axis : Contact.A Q e n) (hit : ∃ a, Q n a) : RRContact Q e n := by
  obtain ⟨⟨_,bare,ret⟩,_⟩ := polar_local given
  obtain ⟨⟨U,u,read⟩,live⟩ := rr_input_view given ee axis hit
  obtain ⟨T,t,back,_⟩ := rr_sweep given u Q (views_self Q)
  have cell := (rr_neutral_iff given ee u read t).mp back
  refine ⟨⟨U,u,read⟩,live,fun _ => rr_sweep given,T,t,cell,fun _ v rd =>
    (rr_neutral_iff given ee v rd t).mpr cell,?_,?_⟩
  · intro V R v rd r
    exact ⟨rr_neutral_iff given ee v rd r,
      fun yes => pencil_cell_unique bare ret r t yes cell,fun same => (same n e).mpr cell⟩
  intro h
  constructor
  · rintro ⟨V,R,v,rd,r,eq,out⟩
    exact ⟨R,.inl r,(rr_neutral_iff given ee v rd r).mp eq,out⟩
  · rintro ⟨R,ok,yes,out⟩
    have r := ok.elim id (fun blank => (blank n e yes).elim)
    exact ⟨U,R,u,read,r,(rr_neutral_iff given ee u read r).mpr yes,out⟩

/-- Using the returning witness of n itself as the test is generally
    impossible. For positive n this can happen only at the unit. -/
theorem rr_outer_hit (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e) (pn : ro_positive Q e o n)
    (t : SameViews Q T) (read : RRReads Q e n T) (hit : T n e) : SameRow Q n e := by
  have rn := am_star_axis w (ro_self w pn.1)
  obtain ⟨u,ru,_,_,nu,un,_⟩ := am_inverse w rn pn.2
  have raw : RRRaw Q e n n := ⟨T,.inl t,hit,read⟩
  have init := ((rr_view_law w sol ee).2 n pn).2.2.2.2.1 n
  have uu := (rr_initial w pn nu).mp (init.mp raw)
  have cube : hs_cube Q e o u e := ⟨n,uu,un⟩
  have ue := hs_real_cube w (ro_self w (cut_inverse w pn nu).1) am_star_one cube
    ⟨e,am_one_left,am_one_left⟩
  exact (am_cancel w (cut_inverse w pn nu).2 un (am_one_right w ru)).mpr (am_rev ue)

/-- All positive inputs lie in the live case. -/
def RRContactLaw (Q : X → X → Prop) (e o : X) : Prop :=
  (∀ n, Contact.A Q e n → (∃ a, Q n a) → RRContact Q e n) ∧
  ∀ n, ro_positive Q e o n → RRContact Q e n ∧
    (∀ h, RRTwice Q e n h ↔ RRInitial Q e o n h) ∧
    ∀ T, SameViews Q T → RRReads Q e n T → T n e → SameRow Q n e

theorem rr_contact_law (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e) : RRContactLaw Q e o := by
  have given := polar_recover sol ee
  refine ⟨fun _ => rr_contact given ee,?_⟩
  intro n pn
  have live := ((polar_local given).2 n).resolve_right
    (fun no => pn.2 ((am_is_zero w).mp (fun a ha => no ⟨a,ha⟩)))
  have contact := rr_contact given ee (frame_direction.mpr (am_star_axis w (ro_self w pn.1))) live
  obtain ⟨_,_,_,_,_,twice⟩ := contact.2.2.2
  have raw := ((rr_view_law w sol ee).2 n pn).2.2.2.2.1
  exact ⟨contact,fun h => (twice h).trans (raw h),fun _ => rr_outer_hit w sol ee pn⟩

#print axioms RRNeutral
#print axioms RRTwice
#print axioms rr_input_view
#print axioms RRSweep
#print axioms rr_sweep
#print axioms rr_neutral_iff
#print axioms RRContact
#print axioms rr_contact
#print axioms rr_outer_hit
#print axioms RRContactLaw
#print axioms rr_contact_law

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
