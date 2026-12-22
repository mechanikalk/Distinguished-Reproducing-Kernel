import ParticleBalance

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Pair the two edge responses with the adjoints of the
    input rows. All four readings may be complex scalars. -/
def ExchangeForm (Q : X → X → Prop) (e o m n u d x y a b z : X) : Prop :=
  ∃ i j, am_star Q e o x i ∧ am_star Q e o y j ∧ ExchangePair Q e o m n u d i j a b z

theorem particle_form_factor (w : rw_marked Q e o f M D₀ P)
    (mu : am_mul Q e o m u g) (nd : am_mul Q e o n d g)
    (ru : Aligned Q e u) (rd : Aligned Q e d)
    (ry : Aligned Q e y) (ra : Aligned Q e a) (rb : Aligned Q e b)
    (yi : IntrinsicSum Q y i x) (bj : IntrinsicSum Q b j a)
    (si : am_star Q e o i I) (ij : am_mul Q e o I j p) (gp : am_mul Q e o g p z) :
    ∀ v, ExchangeForm Q e o m n u d x y a b v ↔ SameRow Q v z := by
  have ri := am_star_axis w (am_star_rev w si)
  intro v
  constructor
  · rintro ⟨X₁,X₂,sx,sy,pair⟩
    obtain ⟨_,uy⟩ := (an_group w).reversible.toProbeSum.total X₂ I
    have same := am_star_congr w (ap_star_add w sy si yi uy) sx am_refl
    exact (particle_balance_factor w mu nd ru rd (am_star_axis w (am_star_rev w sx))
      (am_star_axis w (am_star_rev w sy)) ra rb ((ag_rows w am_refl am_refl same).mp uy)
      bj ij gp v).mp pair
  intro eq
  obtain ⟨Y,ry',sy,_⟩ := am_star_total w ry
  obtain ⟨Z,zi⟩ := (an_group w).reversible.toProbeSum.total Y I
  exact ⟨Z,Y,ap_star_add w sy si yi zi,sy,
    (particle_balance_factor w mu nd ru rd (an_sum_axis w ry' ri zi) ry' ra rb zi bj ij gp v).mpr eq⟩

/-- Swapping the two arguments conjugates the value. -/
theorem particle_hermitian (w : rw_marked Q e o f M D₀ P)
    (mu : am_mul Q e o m u g) (nd : am_mul Q e o n d g)
    (ru : Aligned Q e u) (rd : Aligned Q e d) (sg : am_star Q e o g g)
    (rx : Aligned Q e x) (ry : Aligned Q e y) (ra : Aligned Q e a) (rb : Aligned Q e b) :
    ∃ z t, am_star Q e o z t ∧
      (∀ v, ExchangeForm Q e o m n u d x y a b v ↔ SameRow Q v z) ∧
      ∀ v, ExchangeForm Q e o m n u d a b x y v ↔ SameRow Q v t := by
  obtain ⟨i,yi⟩ := (an_group w).reversible.onto y x
  obtain ⟨j,bj⟩ := (an_group w).reversible.onto b a
  have ri := az_diff_axis w ry rx yi
  have rj := az_diff_axis w rb ra bj
  obtain ⟨I,rI,si,is',_⟩ := am_star_total w ri
  obtain ⟨J,rJ,sj,_⟩ := am_star_total w rj
  obtain ⟨p,ij,_⟩ := am_total w rI j
  obtain ⟨q,ji,_⟩ := am_total w rJ i
  obtain ⟨z,gp,_⟩ := am_total w (am_star_axis w sg) p
  obtain ⟨t,gq,_⟩ := am_total w (am_star_axis w sg) q
  exact ⟨z,t,am_anti w sg (am_anti w is' sj ij ji) gp (aq_comm w gq (am_closed w ji ri)),
    particle_form_factor w mu nd ru rd ry ra rb yi bj si ij gp,
    particle_form_factor w mu nd ru rd rb rx ry bj yi sj ji gq⟩

/-- The diagonal is the common count times a recovered squared
    norm. It vanishes exactly on equal neighboring readings. -/
theorem particle_edge_energy (w : rw_marked Q e o f M D₀ P)
    (mu : am_mul Q e o m u g) (nd : am_mul Q e o n d g)
    (ru : Aligned Q e u) (rd : Aligned Q e d) (pg : ro_positive Q e o g)
    (rx : Aligned Q e x) (ry : Aligned Q e y) :
    ∃ i p z, IntrinsicSum Q y i x ∧ ap_value Q e o i i p ∧ am_mul Q e o g p z ∧
      ro_real_square Q e o z ∧ (SameRow Q z o ↔ SameRow Q x y) ∧
      ∀ v, ExchangeForm Q e o m n u d x y x y v ↔ SameRow Q v z := by
  obtain ⟨i,yi⟩ := (an_group w).reversible.onto y x
  have ri := az_diff_axis w ry rx yi
  obtain ⟨I,rI,si,is',_⟩ := am_star_total w ri
  obtain ⟨p,ii,_⟩ := am_total w rI i
  obtain ⟨z,gp,_⟩ := am_total w (am_closed w mu ru) p
  have diag := hs_pair_product w is' (aq_comm w ii ri)
  refine ⟨i,p,z,yi,diag,gp,ro_product w pg.1 (ro_diag w diag) gp,?_,
    particle_form_factor w mu nd ru rd ry rx ry yi yi si ii gp⟩
  constructor
  · intro eq
    have po := ((am_zero w gp).mp eq).resolve_left pg.2
    have io : SameRow Q i o := by
      rcases (am_zero w ii).mp po with h|h
      · exact am_star_congr w is' am_star_zero h
      exact h
    exact am_rev ((rc_add_zero w io).mp yi)
  intro same
  have io := (an_group w).cancel yi (((an_group w).reversible.toProbeSum.zero (ra_origin w) y).2) same
  exact (am_zero w gp).mpr (.inr ((am_zero w ii).mpr (.inr io)))

#print axioms ExchangeForm
#print axioms particle_form_factor
#print axioms particle_hermitian
#print axioms particle_edge_energy
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
