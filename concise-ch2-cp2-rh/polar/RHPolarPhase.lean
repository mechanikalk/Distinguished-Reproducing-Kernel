import RHChartWord
import RHNormalizedCross

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b x p q t : X} {sign : Bool} {A B : X × X}
variable {ι : Type} {α β : ι} {Y : ι → X × X}
variable {F : (ι → ι → X → Prop) → X → Prop}

/-- Unit factor of the actual signed comparison before any diagonal
    normalization. No phase is assigned to a zero comparison. -/
def PolarPhaseEdge (Q : X → X → Prop) (e o : X) (sign : Bool)
    (A B : X × X) (p : X) :=
  ∃ a, hs_form Q e o sign A B a ∧ EndpointPhase Q e o a p

/-- CDI 54. Multiply the separate unit factors in the order of the word. -/
def PolarPhase (Q : X → X → Prop) (e o : X) (sign : Bool) {ι : Type}
    (Y : ι → X × X) (F : (ι → ι → X → Prop) → X → Prop) :=
  F (fun i j => PolarPhaseEdge Q e o sign (Y i) (Y j))

theorem polar_phase_multiply (w : rw_marked Q e o f M D P)
    (ap : EndpointPhase Q e o a p) (bq : EndpointPhase Q e o b q)
    (ab : am_mul Q e o a b x) (pq : am_mul Q e o p q t) :
    EndpointPhase Q e o x t := by
  obtain ⟨⟨i,pi,ip⟩,r,pr,rp⟩ := ap
  obtain ⟨⟨j,qj,jq⟩,s,ps,sq⟩ := bq
  obtain ⟨k,ij,_⟩ := am_total w (am_star_axis w (am_star_rev w pi)) j
  obtain ⟨d,rs,_⟩ := am_total w (ad_axis w rp) s
  exact ⟨⟨k,ac_star_product w pi qj pq ij,aq_quad w ip jq pq ij am_one_left⟩,
    d,ro_times w pr ps rs,aq_quad w rp sq rs pq ab⟩

/-- The outgoing normalization changes the magnitude by a positive
    factor, even when the two endpoint heights differ. -/
theorem polar_phase_edge (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (pos : ∃ d, hs_form Q e o sign A A d ∧ ro_positive Q e o d)
    (edge : CycleEdge Q e o sign A B x) :
    PolarPhaseEdge Q e o sign A B p ↔ EndpointPhase Q e o x p := by
  obtain ⟨_,a,aa,ab,_,_,xd⟩ := edge
  obtain ⟨_,ii,pd⟩ := pos
  have xa := am_move w xd am_refl (hs_unique w aa ii) am_refl
  constructor
  · rintro ⟨_,h,phase⟩
    exact (positive_phase w pin pd (am_move w xa am_refl am_refl (hs_unique w ab h))).mpr phase
  exact fun phase => ⟨a,ab,(positive_phase w pin pd xa).mp phase⟩

/-- On a defined word of any length, the ordered product of the phases
    is exactly the phase of its product of outgoing ratios. -/
theorem polar_phase_word (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (path : EdgeWord Q e o α β F)
    (diag : ∀ i, ∃ d, hs_form Q e o sign (Y i) (Y i) d ∧ ro_positive Q e o d)
    (h : CycleProduct Q e o sign Y F x) :
    PolarPhase Q e o sign Y F p ↔ EndpointPhase Q e o x p := by
  let E := fun i j => CycleEdge Q e o sign (Y i) (Y j)
  let U := fun i j => PolarPhaseEdge Q e o sign (Y i) (Y j)
  have read {q : X} (g : F U q) : EndpointPhase Q e o x q :=
    word_compare (U:=E) (V:=U) path (fun _ _ => EndpointPhase Q e o)
      (fun i _ _ _ a b => (polar_phase_edge w pin (diag i) a).mp b)
      (fun _ _ _ _ _ _ _ _ _ => polar_phase_multiply w) h g
  refine ⟨read,?_⟩
  intro phase
  obtain ⟨q,prod,_⟩ := word_lift (U:=E) (V:=U) w path (by
    intro i j a edge
    have live := cycle_edge_live w edge
    obtain ⟨u,ph,_⟩ := endpoint_phase w pin live.1 live.2
    obtain ⟨_,star,_⟩ := ph.1
    exact ⟨u,(polar_phase_edge w pin (diag i) edge).mpr ph,am_star_axis w star⟩) h
  have live := cycle_live w path h
  obtain ⟨_,_,only⟩ := endpoint_phase w pin live.1 live.2
  have eq := (only q (read prod)).trans (only p phase).symm
  cases eq
  exact prod

/-- Equality of the two graphs, with no chosen product or phase. -/
theorem polar_phase_cycle (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (path : EdgeWord Q e o α β F)
    (diag : ∀ i, ∃ d, hs_form Q e o sign (Y i) (Y i) d ∧ ro_positive Q e o d) :
    PolarPhase Q e o sign Y F p ↔
      ∃ x, CycleProduct Q e o sign Y F x ∧ EndpointPhase Q e o x p := by
  constructor
  · intro h
    obtain ⟨x,prod,_⟩ := word_lift
      (U:=fun i j => PolarPhaseEdge Q e o sign (Y i) (Y j))
      (V:=fun i j => CycleEdge Q e o sign (Y i) (Y j)) w path (by
        rintro i j u ⟨a,edge,unit,r,pr,ru⟩
        obtain ⟨_,ii,pd⟩ := diag i
        have nu := fun z => am_one_live w ((norm_zero w unit).mpr z)
        obtain ⟨b,hb⟩ := cycle_edge_exists (A₁:=Y i) (A₂:=Y j) w ii edge
          pd.2 (aq_live w ru pr.2 nu)
        exact ⟨b,hb,(cycle_edge_live w hb).1⟩) h
    exact ⟨x,prod,(polar_phase_word w pin path diag prod).mp h⟩
  rintro ⟨x,prod,phase⟩
  exact (polar_phase_word w pin path diag prod).mpr phase

/-- Precisely the visited comparisons must be live. On this domain the
    unit phase exists and is unique. -/
theorem polar_phase_domain (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (path : EdgeWord Q e o α β F)
    (diag : ∀ i, ∃ d, hs_form Q e o sign (Y i) (Y i) d ∧ ro_positive Q e o d) :
    Visits e F (fun i j => ¬ hs_form Q e o sign (Y i) (Y j) o) ↔
    ∃ p, PolarPhase Q e o sign Y F p ∧ ∀ q, PolarPhase Q e o sign Y F q → q = p := by
  let D := fun i j => ¬ hs_form Q e o sign (Y i) (Y j) o
  have nd (i : ι) : D i i := by
    obtain ⟨_,ii,pd⟩ := diag i
    exact fun h => pd.2 (hs_unique w ii h)
  have ra (i : ι) : Aligned Q e (Y i).1 := by
    obtain ⟨_,ii,_⟩ := diag i
    exact (hs_args w ii).1
  have tests (x : X) : F (fun i j a => D i j ∧ a = e) x ↔
      F (fun i j a => (D i i ∧ D i j) ∧ a = e) x :=
    automorphy_word path (fun i _ _ => ⟨fun h => ⟨⟨nd i,h.1⟩,h.2⟩,
      fun h => ⟨h.1.2,h.2⟩⟩)
  have domain := cycle_domain (sign:=sign) (A:=Y) w path ra
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨a,prod⟩ := domain.mpr ⟨x,(tests x).mp h⟩
    have live := cycle_live w path prod
    obtain ⟨p,ph,only⟩ := endpoint_phase w pin live.1 live.2
    exact ⟨p,(polar_phase_word w pin path diag prod).mpr ph,
      fun q g => only q ((polar_phase_word w pin path diag prod).mp g)⟩
  rintro ⟨_,h,_⟩
  obtain ⟨a,prod,_⟩ := (polar_phase_cycle w pin path diag).mp h
  obtain ⟨x,t⟩ := domain.mp ⟨a,prod⟩
  exact ⟨x,(tests x).mpr t⟩

#print axioms PolarPhaseEdge
#print axioms PolarPhase
#print axioms polar_phase_multiply
#print axioms polar_phase_edge
#print axioms polar_phase_word
#print axioms polar_phase_cycle
#print axioms polar_phase_domain
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
