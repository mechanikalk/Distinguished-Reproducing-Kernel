import ParticleHermitian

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

/-- The measured size of each endpoint weights its response.
    The common total is also the scale in the Hermitian form. -/
def ReportEdge (Q : X → X → Prop) (e o m n u d g : X) : Prop :=
  am_mul Q e o m u g ∧ am_mul Q e o n d g ∧ rc_count Q e o g ∧ ro_positive Q e o g ∧
  (∀ x y a b, Aligned Q e x → Aligned Q e y → Aligned Q e a → Aligned Q e b →
    ∃ i j p z, IntrinsicSum Q y i x ∧ IntrinsicSum Q b j a ∧
      am_mul Q e o i j p ∧ am_mul Q e o g p z ∧ Aligned Q e z ∧
      (∀ v, ExchangePair Q e o m n u d x y a b v ↔ SameRow Q v z) ∧
      ∀ v, ExchangePair Q e o m n u d a b x y v ↔ SameRow Q v z) ∧
  (∀ x y a b, Aligned Q e x → Aligned Q e y → Aligned Q e a → Aligned Q e b →
    ∃ z t, am_star Q e o z t ∧
      (∀ v, ExchangeForm Q e o m n u d x y a b v ↔ SameRow Q v z) ∧
      ∀ v, ExchangeForm Q e o m n u d a b x y v ↔ SameRow Q v t) ∧
  ∀ x y, Aligned Q e x → Aligned Q e y →
    ∃ i p z, IntrinsicSum Q y i x ∧ ap_value Q e o i i p ∧ am_mul Q e o g p z ∧
      ro_real_square Q e o z ∧ (SameRow Q z o ↔ SameRow Q x y) ∧
      ∀ v, ExchangeForm Q e o m n u d x y x y v ↔ SameRow Q v z

theorem particle_report_edge (w : rw_marked Q e o f M D₀ P)
    (mu : am_mul Q e o m u g) (nd : am_mul Q e o n d g)
    (cu : rc_count Q e o u) (cd : rc_count Q e o d)
    (cg : rc_count Q e o g) (pg : ro_positive Q e o g) :
    ReportEdge Q e o m n u d g := by
  have ru := am_star_axis w (rc_self w cu)
  have rd := am_star_axis w (rc_self w cd)
  exact ⟨mu,nd,cg,pg,fun _ _ _ _ => particle_balance w mu nd ru rd,
    fun _ _ _ _ => particle_hermitian w mu nd ru rd (rc_self w cg),
    fun _ _ => particle_edge_energy w mu nd ru rd pg⟩

/-- Count each edge from both ends. The same common total occurs
    on the last two edges, despite the different endpoint sizes. -/
theorem particle_edges (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (rt : am_mul Q e o r t U) :
    ∃ V, ReportEdge Q e o e r U t U ∧
      ReportEdge Q e o r t U k V ∧ ReportEdge Q e o t k k t V := by
  have cr := rc_succ (count_one w) two
  have ct := rc_succ cr three
  have ck := rc_succ ct four
  have cu := count_mul w cr ct rt
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have pt := ro_rise w pr.1 (ro_unit w) three
  have pk := ro_rise w pt.1 (ro_unit w) four
  have pu := ro_times w pr pt rt
  obtain ⟨V,kt,_⟩ := am_total w (am_star_axis w (rc_self w ck)) t
  have tk := aq_comm w kt (am_star_axis w (rc_self w ct))
  have cv := count_mul w ck ct kt
  have pv := ro_times w pk pt kt
  obtain ⟨_,rr,_⟩ := am_total w (ad_axis w rt) r
  have rr' := am_move w rr am_refl am_refl ((an_group w).single
    (ad_right w (an_group w) two am_one_left am_one_left rr) (az_rotate w three two four))
  exact ⟨V,particle_report_edge w am_one_left rt cu ct cu pu,
    particle_report_edge w (particle_reassociate w rr' rt kt) tk cu ck cv pv,
    particle_report_edge w tk kt ck ct cv pv⟩

#print axioms ReportEdge
#print axioms particle_report_edge
#print axioms particle_edges
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
