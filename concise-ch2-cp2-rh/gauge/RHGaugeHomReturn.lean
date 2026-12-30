import RHGaugeHomAction

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f : X} {K L : X → X → X → Prop}

/-- Two scalar coordinates suffice for the entire arrow. Every pair
    occurs, and the coordinates do not depend on a name for its value. -/
theorem gauge_hom_basis (w : rw_marked Q e o f M D P) :
    PlaneFrame Q e o e e f ∧
    (∀ H, GaugeHom Q e o H → ∃ u a b, H e u ∧ FrameSum Q e o e f a b u ∧
      ∀ x c d, H e x → FrameSum Q e o e f c d x → SameRow Q a c ∧ SameRow Q b d) ∧
    ∀ a b, Aligned Q e a → Aligned Q e b → ∃ H u, GaugeHom Q e o H ∧
      H e u ∧ FrameSum Q e o e f a b u := by
  have eo := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).2
  have basis : PlaneFrame Q e o e e f :=
    ⟨am_one_live w,ap_scalar w am_unit,trace_basis w,(ap_coordinates w eo am_zero_left am_unit).2⟩
  have coord {a b x : X} (s : FrameSum Q e o e f a b x) :
      ap_value Q e o x e a ∧ ap_value Q e o x f b := by
    have data := s
    obtain ⟨_,_,ae,bf,_⟩ := data
    exact frame_sum_read w basis s
      (am_one_right w (ad_axis w ae)) (am_one_right w (ad_axis w bf))
  refine ⟨basis,?_,?_⟩
  · intro H h
    obtain ⟨u,hu⟩ := h.1 e am_unit
    obtain ⟨a,b,read⟩ := frame_expansion w basis u
    refine ⟨u,a,b,hu,read,?_⟩
    intro x c d hx other
    have eq := h.2.2.1 e u x hu hx
    exact ⟨ap_unique w (ap_compat w (coord read).1 eq am_refl am_refl) (coord other).1,
      ap_unique w (ap_compat w (coord read).2 eq am_refl am_refl) (coord other).2⟩
  intro a b ra rb
  obtain ⟨u,h⟩ := frame_sum_total w ra rb e f
  exact ⟨fun k x => am_mul Q e o k u x,u,
    gauge_hom_graph (u:=u) w (fun _ _ => Iff.rfl),am_one_left,h⟩

/-- CDI 4. The two first variations have one rank-two module of
    linear maps. The stabilizer acts by transport on line and complement. -/
def GaugeHomLaws (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) :=
  (∀ sign U, hs_form Q e o sign U (e,o) o ↔ SameRow Q U.1 o) ∧
  (∀ sign u a V, GaugeHomJet Q e o sign u a V ↔ Aligned Q e V.1 ∧ am_mul Q e o a u V.2) ∧
  (∀ sign H b, Aligned Q e b → (GaugeHom Q e o H ↔
    ∃ u, ∀ a x, H a x ↔ GaugeHomJet Q e o sign u a (b,x))) ∧
  (∀ u, GaugeHom Q e o (fun a x => am_mul Q e o a u x)) ∧
  (∀ u v, (∀ a x, am_mul Q e o a u x ↔ am_mul Q e o a v x) ↔ SameRow Q u v) ∧
  (∀ u v z, IntrinsicSum Q u v z ↔ ∀ a x y t, am_mul Q e o a u x →
    am_mul Q e o a v y → am_mul Q e o a z t → IntrinsicSum Q x y t) ∧
  (∀ k u v, am_mul Q e o k u v ↔ ∀ a x y, am_mul Q e o a u x → am_mul Q e o a v y →
    am_mul Q e o k x y) ∧
  (∀ sign u v a t, (TangentPair Q e o sign o o u v a ↔ ap_value Q e o u v a) ∧
    (ap_value Q e o u v a → hs_sign Q o sign a t → hs_form Q e o sign (o,u) (o,v) t)) ∧
  (∃ f, PlaneFrame Q e o e e f ∧
    (∀ H, GaugeHom Q e o H → ∃ u a b, H e u ∧ FrameSum Q e o e f a b u ∧
      ∀ x c d, H e x → FrameSum Q e o e f c d x → SameRow Q a c ∧ SameRow Q b d) ∧
    ∀ a b, Aligned Q e a → Aligned Q e b → ∃ H u, GaugeHom Q e o H ∧
      H e u ∧ FrameSum Q e o e f a b u) ∧
  (∀ T, (TableAction K T ↔ TableAction L T) ∧
    (TableAction K T ↔ ∃ R, hs_defined Q e R ∧ (∀ sign, hs_preserves Q e o sign R) ∧
      Equivalent T (ChartPart Q e o R) ∧
      ∀ H G u v, GaugeHom Q e o H → GaugeHom Q e o G → H e u → G e v →
        (T u v ↔ GaugeHomMove Q o R H G))) ∧
  ∀ sign R, hs_preserves Q e o sign R → hs_defined Q e R → ChartPart Q e o R o o →
    (∀ H G u v, GaugeHom Q e o H → GaugeHom Q e o G → H e u → G e v →
      (ChartPart Q e o R u v ↔ GaugeHomMove Q o R H G)) ∧
    ∀ H, GaugeHom Q e o H → ∃ G, GaugeHom Q e o G ∧ GaugeHomMove Q o R H G ∧
      ∀ J, GaugeHom Q e o J → (GaugeHomMove Q o R H J ↔ Equivalent G J)

theorem gauge_hom_laws (w : rw_marked Q e o f M D P)
    (k : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) : GaugeHomLaws Q e o K L := by
  have sol := rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,M,D,P,w,k,l⟩)
  refine ⟨fun sign _ => gauge_hom_complement w sign,fun sign _ _ _ => gauge_hom_jet w sign,
    fun sign _ _ rb => gauge_hom_chart w sign rb,
    fun u => gauge_hom_graph (u:=u) w (fun _ _ => Iff.rfl),fun _ _ => gauge_hom_equal w,
    fun _ _ _ => gauge_hom_sum w,fun _ _ _ => gauge_hom_scale w,
    fun sign _ _ _ _ => gauge_hom_metric w sign,⟨f,gauge_hom_basis w⟩,
    fun T => ⟨(hs_same_group sol T).2,gauge_hom_stabilizer w k l T⟩,?_⟩
  intro sign R law all fixed
  exact ⟨fun _ _ _ _ => gauge_hom_transport w k l law all fixed,
    fun _ => gauge_hom_action w k l law all fixed⟩

theorem gauge_hom_return (h : Concise.ContactInput.datum Q) :
    ∃ e o K L, rax_solution Q e K L ∧ Origin Q o ∧ GaugeHomLaws Q e o K L ∧
      hs_member K L (GaugeHomLaws Q e o K L) := by
  obtain ⟨e,K,L,s,_⟩ := hs_exact_criterion.mp h
  obtain ⟨o,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  have laws := gauge_hom_laws w k l
  exact ⟨e,o,K,L,s,ra_origin w,laws,(hs_member_rule s _).mp laws⟩

#print axioms gauge_hom_basis
#print axioms GaugeHomLaws
#print axioms gauge_hom_laws
#print axioms gauge_hom_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
