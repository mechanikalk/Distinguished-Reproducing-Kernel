import RHCycleNormalize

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

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool}
variable {ι : Type} {α β γ δ : ι}
variable {U V Z : ι → ι → X → Prop} {F : (ι → ι → X → Prop) → X → Prop}
variable {A B : ι → X × X} {R : (X × X) → (X × X) → Prop}

/-- Normalizing each edge and then multiplying cancels both square
    roots at each visit. Only single-valuedness on rows is required. -/
theorem normalized_word (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (path : EdgeWord Q e o α α F)
    (axis : ∀ i j a, U i j a → Aligned Q e a)
    (single : ∀ i j a b, U i j a → U i j b → SameRow Q a b)
    (pos : ∀ i, ∃ d, U i i d ∧ ro_positive Q e o d)
    (h : F U n) (g : F (fun i _ => U i i) d) :
    F (Amplitude Q e o U) x ↔ am_mul Q e o x d n := by
  let W' := DiagonalRoot Q e o U
  let D' := fun i j t => ∃ p q, W' i p ∧ W' j q ∧ am_mul Q e o p q t
  obtain ⟨r,hr,back,rr,nd⟩ := root_product w pin path single pos g
  have rd := am_closed w rr (ad_axis w rr)
  obtain ⟨_,_,s,rs,ds⟩ := word_zip (U:=fun i _ => W' i) (V:=fun _ j => W' j) (Z:=D') w path (by
    intro i j p q hp hq
    have rp := (diagonal_live w hp).1
    obtain ⟨t,pq,_⟩ := am_total w rp q
    exact ⟨rp,(diagonal_live w hq).1,t,pq,p,q,hp,hq,pq⟩) hr back
  have eq : s = d := pin (rw_exact pin rd) (am_congr w rs rr am_refl am_refl)
  subst s
  have forward {y : X} (val : F (Amplitude Q e o U) y) : am_mul Q e o y d n := by
    obtain ⟨_,_,_,yd,ng⟩ := word_zip (U:=Amplitude Q e o U) (V:=D') (Z:=U) w path (by
      rintro i j a t ha ⟨p,q,hp,hq,pq⟩
      obtain ⟨b,at',hb⟩ := amplitude_product w single ha hp hq pq
      exact ⟨ad_axis w at',am_closed w pq (diagonal_live w hq).1,b,at',hb⟩) val ds
    exact am_move w yd am_refl am_refl (word_single w path single ng h)
  refine ⟨forward,?_⟩
  intro xd
  obtain ⟨y,hy,_⟩ := word_lift (U:=U) (V:=Amplitude Q e o U) w path (by
    intro i j a ha
    obtain ⟨_,hp⟩ := diagonal_root w pin (pos i)
    obtain ⟨_,hq⟩ := diagonal_root w pin (pos j)
    exact amplitude_exists w hp hq ha (axis i j a ha)) h
  have yx : y = x := pin (rw_exact pin (ad_axis w xd))
    ((am_cancel w nd (aq_comm w (forward hy) rd) (aq_comm w xd rd)).mpr am_refl)
  cases yx
  exact hy

/-- Both products in the cleared cycle identity are obtained from
    the same signed pairings as the outgoing ratios. -/
theorem cycle_cleared (w : rw_marked Q e o f M D P) (path : EdgeWord Q e o α β F)
    (h : CycleProduct Q e o sign A F x) :
    ∃ d n, F (fun i _ => hs_form Q e o sign (A i) (A i)) d ∧
      F (fun i j => hs_form Q e o sign (A i) (A j)) n ∧
      ¬ SameRow Q d o ∧ ¬ SameRow Q n o ∧ am_mul Q e o x d n := by
  let E := fun i j => CycleEdge Q e o sign (A i) (A j)
  let G := fun i j => hs_form Q e o sign (A i) (A j)
  obtain ⟨d,hd,nd⟩ := word_map (U:=E) (V:=fun i _ => G i i) path
    (fun _ _ _ b => ¬ SameRow Q b o ∧ Aligned Q e b) (by
      rintro _ _ _ ⟨a,_,ha,_,na,_⟩
      exact ⟨a,ha,na,hs_axis w ha⟩) (by
      intro _ _ _ _ _ _ b _ la lb _
      obtain ⟨t,prod,_⟩ := am_total w la.2 b
      exact ⟨t,prod,aq_live w prod la.1 lb.1,am_closed w prod lb.2⟩) h
  obtain ⟨_,_,n,xd,hn⟩ := word_zip (U:=E) (V:=fun i _ => G i i) (Z:=G) w path (by
    rintro i j r s ⟨_,a,aa,ab,_,_,rd⟩ hs
    exact ⟨ad_axis w rd,hs_axis w hs,a,am_move w rd am_refl (hs_unique w aa hs) am_refl,ab⟩) h hd
  exact ⟨d,n,hd,hn,nd.1,aq_live w xd (cycle_live w path h).2 nd.1,xd⟩

theorem cycle_amplitude (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (path : EdgeWord Q e o α α F)
    (diag : ∀ i, ∃ d, hs_form Q e o sign (A i) (A i) d ∧ ro_positive Q e o d)
    (h : CycleProduct Q e o sign A F x) :
    ∀ y, F (Amplitude Q e o (fun i j => hs_form Q e o sign (A i) (A j))) y ↔ y = x := by
  obtain ⟨d,n,hd,hn,nd,_,xd⟩ := cycle_cleared w path h
  have rd := word_product (U:=fun i _ => hs_form Q e o sign (A i) (A i)) path (Aligned Q e)
    (fun _ _ _ => hs_axis w) (fun _ _ _ _ rb prod => am_closed w prod rb) hd
  intro y
  refine (normalized_word (U:=fun i j => hs_form Q e o sign (A i) (A j)) w pin path (fun _ _ _ => hs_axis w)
    (fun _ _ _ _ => hs_unique w) diag hn hd).trans ?_
  exact ⟨fun yd => pin (rw_exact pin (ad_axis w xd))
    ((am_cancel w nd (aq_comm w yd rd) (aq_comm w xd rd)).mpr am_refl),fun eq => by cases eq; exact xd⟩

#print axioms normalized_word
#print axioms cycle_cleared
#print axioms cycle_amplitude
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
