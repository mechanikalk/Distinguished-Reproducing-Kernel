import RHEndpoint
import RHWeyl
import RHNodes
import RHTransfer
import RHTraceLaws
import RHSymmetric
import Response

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d x y z t s q u v k m n j : X}
variable {K L : X → X → X → Prop}

/-- The exact test for a set of parameters. The family Z is arbitrary.
    No correspondence with the zeros of an analytic function is assumed. -/
theorem family_criterion (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (face : (∀ i j k, K i j k ↔ ac_compact Q e o i j k) ∨
      (∀ i j k, K i j k ↔ ac_partner Q e o i j k)) (Z : X → Prop) :
    ((∀ s, Aligned Q e s → Z s → Critical Q e o s) ↔
      (∀ s t, Aligned Q e s → Z s → IntrinsicSum Q s t e → ∃ z, K s s z ∧ K t t z)) ∧
    ((∀ s, Aligned Q e s → Z s → Critical Q e o s) ↔
      (∀ s c, Aligned Q e s → Z s → Casimir Q e o s c → am_star Q e o c c) ∧
      (∀ s, Aligned Q e s → Z s → am_star Q e o s s → IntrinsicSum Q s s e)) := by
  constructor
  · constructor
    · exact fun h s _ rs zs st => (channel_diagonal w pin face rs st).mpr (h s rs zs)
    intro h s rs zs
    obtain ⟨t,st⟩ := (an_group w).reversible.onto s e
    exact (channel_diagonal w pin face rs st).mp (h s t rs zs st)
  constructor
  · intro h
    exact ⟨fun s _ rs zs hc => (casimir_real w pin hc).mpr (.inr (h s rs zs)),
           fun s rs zs ss => (line_at w ss).mp (h s rs zs)⟩
  rintro ⟨real,mid⟩ s rs zs
  obtain ⟨c,_,hc⟩ := casimir_total w pin rs
  have p := (hc c).mpr rfl
  exact ((casimir_real w pin p).mp (real s c rs zs p)).elim
    (fun ss => ⟨s,ss,mid s rs zs ss⟩) (fun line => line)

/-- Statements of the finite spectral calculation on the actual two tables. -/
def SpectralLaws (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  EndpointLaws Q e o K L ∧ NodeLaws Q e o K L ∧
  (∃ f M H, pmx_map Q M ∧ M o e ∧ rw_step Q e f M ∧ RootMotion Q e H ∧
    TransferLaws Q e o (Walk M H o) ∧
    ∀ i, Turn Q e o i → ReadingLaws Q e o f i (Walk M H o) K L ∧
      PacketLaws Q e o i (Walk M H o) K L ∧ PathDependence Q e o i (Walk M H o) K L ∧
      CompositeLaws Q e o i (Walk M H o) K L ∧ TraceLaws Q e o i (Walk M H o) K L ∧
      CoreLaws Q e o i (Walk M H o) K L) ∧
  (∀ p t x y v z a, am_star Q e o p t → am_mul Q e o p x y → am_mul Q e o t v z →
    (ap_value Q e o y v a ↔ ap_value Q e o x z a)) ∧
  (∀ (I : Type) (grade : I → X) (A : I → I → X → Prop),
    (∀ i, rc_count Q e o (grade i)) →
    (∀ i j a, A i j a → IntrinsicSum Q (grade i) e (grade j)) →
    ∀ v : I → X, (∀ j, ∃ y, Incoming Q e o A v j y ∧ SameRow Q (v j) y) →
      ∀ j, SameRow Q (v j) o) ∧
  (∀ d z, am_mul Q e o d z e → (¬ SameRow Q d o) ∧ (¬ SameRow Q z o)) ∧
  (∀ s, Aligned Q e s → ∃ t c, IntrinsicSum Q s t e ∧
    (∀ z, Casimir Q e o s z ↔ z=c) ∧
    (∀ a, Casimir Q e o a c ↔ a = s ∨ a = t) ∧
    (∀ n, Boundary Q e o n s ↔ Boundary Q e o n t) ∧
    (∃ a b x y, Exponents Q o s t a b x y ∧ Exponents Q o t s b a y x ∧
      (∃ j, IntrinsicSum Q e e j ∧ IntrinsicSum Q x y j) ∧
      (∃ k, am_mul Q e o x y k ∧ IntrinsicSum Q k c o) ∧
      (am_star Q e o a b ↔ Critical Q e o s)) ∧
    (am_star Q e o c c ↔ am_star Q e o s s ∨ Critical Q e o s) ∧
    ((∃ z, K s s z ∧ K t t z) ↔ Critical Q e o s) ∧
    ((∃ z, L s s z ∧ L t t z) ↔ Critical Q e o s) ∧
    ((¬ am_star Q e o s s) →
      ∃ a, am_mul Q e o a t s ∧ (∀ u, am_mul Q e o u t s → u=a) ∧
        ((hs_central K (am_mul Q e o a) ∧ hs_central L (am_mul Q e o a)) ↔ Critical Q e o s) ∧
        ∀ x, (¬ SameRow Q x o) → ∃ m r y z v,
          am_star Q e o a m ∧ am_mul Q e o a r e ∧ am_mul Q e o a x y ∧
          am_mul Q e o m y z ∧ am_mul Q e o r y v ∧ SameRow Q v x ∧
          (SameRow Q z v ↔ Critical Q e o s))) ∧
  (∃ s, Aligned Q e s ∧ (¬ am_star Q e o s s) ∧ Critical Q e o s) ∧
  (∃ s, Aligned Q e s ∧ (¬ am_star Q e o s s) ∧ ¬ Critical Q e o s) ∧
  (am_star Q e o o o ∧ ¬ Critical Q e o o)

theorem spectral_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ i j z, K i j z ↔ ac_compact Q e o i j z)
    (l' : ∀ i j z, L i j z ↔ ac_partner Q e o i j z) :
    SpectralLaws Q e o K L := by
  obtain ⟨H,h⟩ := root_exists w
  refine ⟨endpoints w pin k' l',node_laws w k' l',
    ⟨f,M,H,w.2.1,w.2.2.1,w.2.2.2.2.2.2.1,h,transfer_laws w pin h,
      fun _ hi => ⟨reading_laws w pin hi h k' l',packet_laws w pin hi h k' l',
        path_dependence w pin hi h k' l',composite_laws w pin hi h k' l',
        trace_laws w pin hi h k' l',core_laws w pin hi h k' l'⟩⟩,
    fun _ _ _ _ _ _ _ => adjoint_pairing w,fun _ => forward_fixed w,
    fun _ _ => reciprocal_nonzero w,?_,line_examples w⟩
  intro s rs
  obtain ⟨t,st⟩ := (an_group w).reversible.onto s e
  obtain ⟨c,_,hc⟩ := casimir_total w pin rs
  have cs := (hc c).mpr rfl
  exact ⟨t,c,st,hc,casimir_fibre w pin st cs,boundary_swap w st,
    exponent_pair w st cs,casimir_real w pin cs,
    channel_diagonal w pin (.inl k') rs st,channel_diagonal w pin (.inr l') rs st,
    mode_test w pin k' l' rs st⟩

/-- The spectral calculation uses the selected tables. Every endpoint
    recovers it for its own tables and verifies its inherited record. -/
theorem persistent (sol : rax_solution Q e K L) (pin : DistinctAxis Q e) :
    ∃ o, Origin Q o ∧ SpectralLaws Q e o K L ∧
      ∀ U V T, hs_course K L (SpectralLaws Q e o K L) U V T →
        SpectralLaws Q e o U V ∧ hs_member U V T ∧ hs_member U V (SpectralLaws Q e o U V) := by
  obtain ⟨o,f,M,D,P,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have law := spectral_laws w pin k' l'
  refine ⟨o,ra_origin w,law,?_⟩
  intro U V T path
  obtain ⟨a,b,eq⟩ := hs_course_exact sol pin path
  have rule := hs_member_rule (hs_replace_tables sol a b)
  have current : SpectralLaws Q e o U V := spectral_laws w pin
    (fun i j z => (a i j z).trans (k' i j z)) (fun i j z => (b i j z).trans (l' i j z))
  exact ⟨current,(rule T).mp (eq.mpr law),(rule _).mp current⟩

/-- This result starts at the literal datum. It needs no field instance,
    analytic realization, prescribed family or additional axiom. -/
theorem from_datum (h : Concise.ContactInput.datum Q) :
    ∃ e o K L, Origin Q o ∧ hs_shared Q e K L ∧ SpectralLaws Q e o K L ∧
      ∀ U V T, hs_course K L (SpectralLaws Q e o K L) U V T →
        SpectralLaws Q e o U V ∧ hs_member U V T ∧ hs_member U V (SpectralLaws Q e o U V) := by
  obtain ⟨e,K,L,sol,pin⟩ := hs_exact_criterion.mp h
  obtain ⟨o,zero,laws,keep⟩ := persistent sol pin
  exact ⟨e,o,K,L,zero,hs_at_pair sol pin,laws,keep⟩

/-- The example supports a genuine first reply, then all finite histories. -/
theorem model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop),
      Concise.ContactInput.datum Q ∧ Origin Q o ∧ SpectralLaws Q e o K L ∧
      hs_member K L (SpectralLaws Q e o K L) ∧ (∃ A, FullReply K A) ∧
      ∀ A, FullReply K A → ∀ U V T, hs_course A (hs_dual A) (SpectralLaws Q e o K L) U V T →
        hs_ongoing Q e U V ∧ SpectralLaws Q e o U V ∧
          hs_member U V T ∧ hs_member U V (SpectralLaws Q e o U V) := by
  obtain ⟨X,Q,e,K,L,h,ongoing,_,next,_⟩ := hs_response_exists
  obtain ⟨sol,pin⟩ := hs_shared_recover (hs_ongoing_iff.mp ongoing).1
  obtain ⟨o,zero,laws,keep⟩ := persistent sol pin
  refine ⟨X,Q,e,o,K,L,h,zero,laws,(hs_member_rule sol _).mp laws,next,?_⟩
  intro A run U V T path
  have full := hs_after_reply (L := L) run path
  exact ⟨(hs_later ongoing full).1,keep U V T full⟩

#print axioms family_criterion
#print axioms persistent
#print axioms from_datum
#print axioms model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
