import RHBasisSum

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {I J : X → Prop} {H G : (X → X → Prop) → X → Prop} {A B : X → X → Prop}

variable {C : X → X → Prop}

/-- Scaling a rational vector is a total single-valued operation on the
    recovered scalars. Keep multiplication as a relation throughout. -/
theorem basis_sum_scale (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hd : rc_count Q e o d) (vec : BasisVector Q e o I A) :
    BasisVector Q e o I (fun i b => ∃ a, A i a ∧ am_mul Q e o d a b) ∧
    ∀ i a, I i → A i a → ∀ b, (∃ x, A i x ∧ am_mul Q e o d x b) ↔ am_mul Q e o d a b := by
  have rd := zr_whole w (.inl hd)
  have eq : ∀ i a, I i → A i a → ∀ b, (∃ x, A i x ∧ am_mul Q e o d x b) ↔ am_mul Q e o d a b := by
    intro i a hi ia b
    refine ⟨?_,fun ab => ⟨a,ia,ab⟩⟩
    rintro ⟨x,ix,dx⟩
    have xa := (vec i hi).2.2 x a ix ia
    subst x
    exact dx
  refine ⟨?_,eq⟩
  intro i hi
  obtain ⟨⟨a,ia⟩,rat,_⟩ := vec i hi
  obtain ⟨b,da,_⟩ := am_total w (zr_axis w rd) a
  refine ⟨⟨b,a,ia,da⟩,fun z hz => zr_mul w rd (rat a ia) ((eq i a hi ia z).mp hz),?_⟩
  intro u v hu hv
  have du := (eq i a hi ia u).mp hu
  have dv := (eq i a hi ia v).mp hv
  exact pin (rw_exact pin (am_closed w dv (zr_axis w (rat a ia))))
    (am_congr w du dv am_refl am_refl)

/-- A single positive count clears every weight. The same count
    multiplies the target polynomial coefficient by coefficient. -/
theorem basis_sum_clear (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (s : IndexSum Q o I H) (vec : BasisVector Q e o I C)
    (expansion : BasisExpansion Q e o I H C A) :
    ∃ d, ∃ B U : X → X → Prop, rc_count Q e o d ∧ ¬ SameRow Q d o ∧
      (∀ i a, I i → B i a → Whole Q e o a) ∧
      (∀ i a, I i → A i a → ∀ b, B i b ↔ am_mul Q e o d a b) ∧
      (∀ i a, I i → C i a → ∀ b, U i b ↔ am_mul Q e o d a b) ∧
      BasisVector Q e o I U ∧ BasisExpansion Q e o I H U B := by
  obtain ⟨d,hd,nd,clear⟩ := basis_sum_common w s expansion.1
  obtain ⟨vb,scaleB⟩ := basis_sum_scale w pin hd expansion.1
  obtain ⟨vu,scaleU⟩ := basis_sum_scale w pin hd vec
  refine ⟨d,_,_,hd,nd,?_,scaleB,scaleU,vu,vb,?_⟩
  · rintro i b hi ⟨a,ia,da⟩
    obtain ⟨n,hn,dn⟩ := clear i a hi ia
    have bn := (vb i hi).2.2 b n ⟨a,ia,da⟩ ⟨a,ia,dn⟩
    subst b
    exact hn
  rintro j hj z ⟨a,ja,da⟩
  have read := expansion.2 j hj a ja
  unfold BasisRead at read ⊢
  refine index_mul w pin s read da ?_
  rintro i x y _ ⟨r,t,ir,it,rt⟩ dx
  obtain ⟨b,dr,_⟩ := am_total w (ad_axis w da) r
  exact ⟨b,t,⟨r,ir,dr⟩,it,am_compose w dr rt dx⟩

#print axioms basis_sum_scale
#print axioms basis_sum_clear
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
