import RHProjectorReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d n p x y : X}
variable {ι : Type} {α β γ δ : ι}
variable {U : ι → ι → X → Prop} {F : (ι → ι → X → Prop) → X → Prop}

/-- Multiplication by a positive scalar preserves exactly the same phases.
    At zero there is no unit phase on either side. -/
theorem positive_phase (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (pd : ro_positive Q e o d) (xd : am_mul Q e o x d n) :
    EndpointPhase Q e o x p ↔ EndpointPhase Q e o n p := by
  have rd := am_star_axis w (ro_self w pd.1)
  have forward {q : X} (h : EndpointPhase Q e o x q) : EndpointPhase Q e o n q := by
    obtain ⟨unit,r,pr,rq⟩ := h
    obtain ⟨s,dr,_⟩ := am_total w rd r
    exact ⟨unit,s,ro_times w pd pr dr,am_compose w dr rq (aq_comm w xd rd)⟩
  refine ⟨forward,?_⟩
  intro h
  obtain ⟨unit,r,pr,rp⟩ := h
  have np := fun z => am_one_live w ((norm_zero w unit).mpr z)
  have nn := aq_live w rp pr.2 np
  have nx := fun z => nn ((am_zero w xd).mpr (.inl z))
  obtain ⟨q,hq,_⟩ := endpoint_phase w pin (ad_axis w xd) nx
  obtain ⟨t,_,unique⟩ := endpoint_phase w pin (am_closed w xd rd) nn
  have eq := (unique q (forward hq)).trans (unique p ⟨unit,r,pr,rp⟩).symm
  exact eq ▸ hq

/-- On a positive diagonal, normalizing a closed word divides its
    product by the positive product of the visited diagonals. -/
theorem normalized_phase (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (path : EdgeWord Q e o α α F)
    (axis : ∀ i j a, U i j a → Aligned Q e a)
    (single : ∀ i j a b, U i j a → U i j b → SameRow Q a b)
    (pos : ∀ i, ∃ d, U i i d ∧ ro_positive Q e o d)
    (raw : F U n) :
    ∃ d x, F (fun i _ => U i i) d ∧ ro_positive Q e o d ∧
      F (Amplitude Q e o U) x ∧ am_mul Q e o x d n ∧
      ∀ p, EndpointPhase Q e o x p ↔ EndpointPhase Q e o n p := by
  obtain ⟨d,diag,pd⟩ := word_map (U:=U) (V:=fun i _ => U i i) path
    (fun _ _ _ t => ro_positive Q e o t) (fun i _ _ _ => pos i) (by
      intro _ _ _ _ _ _ t _ pr pt _
      obtain ⟨s,rt,_⟩ := am_total w (am_star_axis w (ro_self w pr.1)) t
      exact ⟨s,rt,ro_times w pr pt rt⟩) raw
  have rn := word_product (U:=U) path (Aligned Q e) axis
    (fun _ _ _ _ r h => am_closed w h r) raw
  obtain ⟨x,xd⟩ := ap_divide w (am_star_axis w (ro_self w pd.1)) rn pd.2
  exact ⟨d,x,diag,pd,(normalized_word w pin path axis single pos raw diag).mpr xd,
    xd,fun _ => positive_phase w pin pd xd⟩

/-- The four factors cancel for the entire cross-ratio graph. A zero
    numerator is allowed and a zero denominator is excluded at both ends. -/
theorem normalized_cross (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (axis : ∀ i j a, U i j a → Aligned Q e a)
    (single : ∀ i j a b, U i j a → U i j b → SameRow Q a b)
    (pos : ∀ i, ∃ d, U i i d ∧ ro_positive Q e o d) :
    (∃ a b c d, U α γ a ∧ U β δ b ∧ U α δ c ∧ U β γ d ∧ CrossFraction Q e o a b c d x) ↔
    (∃ a b c d, Amplitude Q e o U α γ a ∧ Amplitude Q e o U β δ b ∧
      Amplitude Q e o U α δ c ∧ Amplitude Q e o U β γ d ∧ CrossFraction Q e o a b c d x) := by
  obtain ⟨i,hi⟩ := diagonal_root w pin (pos α)
  obtain ⟨j,hj⟩ := diagonal_root w pin (pos β)
  obtain ⟨k,hk⟩ := diagonal_root w pin (pos γ)
  obtain ⟨l,hl⟩ := diagonal_root w pin (pos δ)
  have compare {a b c d : X} (ha : Amplitude Q e o U α γ a) (hb : Amplitude Q e o U β δ b)
      (hc : Amplitude Q e o U α δ c) (hd : Amplitude Q e o U β γ d) :
      ∃ r s t u, U α γ r ∧ U β δ s ∧ U α δ t ∧ U β γ u ∧
        (CrossFraction Q e o a b c d x ↔ CrossFraction Q e o r s t u x) := by
    obtain ⟨ri,ni⟩ := diagonal_live w hi
    obtain ⟨rj,nj⟩ := diagonal_live w hj
    obtain ⟨rk,nk⟩ := diagonal_live w hk
    obtain ⟨rl,nl⟩ := diagonal_live w hl
    obtain ⟨_,ik,_⟩ := am_total w ri k
    obtain ⟨_,jl,_⟩ := am_total w rj l
    obtain ⟨_,il,_⟩ := am_total w ri l
    obtain ⟨_,jk,_⟩ := am_total w rj k
    obtain ⟨r,ar,hr⟩ := amplitude_product w single ha hi hk ik
    obtain ⟨s,bs,hs⟩ := amplitude_product w single hb hj hl jl
    obtain ⟨t,ct,ht⟩ := amplitude_product w single hc hi hl il
    obtain ⟨u,du,hu⟩ := amplitude_product w single hd hj hk jk
    exact ⟨r,s,t,u,hr,hs,ht,hu,cross_diagonal w ni nj nk nl rk rl ik jl il jk
      (aq_comm w ar (am_closed w ik rk)) (aq_comm w bs (am_closed w jl rl))
      (aq_comm w ct (am_closed w il rl)) (aq_comm w du (am_closed w jk rk))
      (ad_axis w ar) (ad_axis w ct)⟩
  constructor
  · rintro ⟨r,s,t,u,hr,hs,ht,hu,h⟩
    obtain ⟨a,ha,_⟩ := amplitude_exists w hi hk hr (axis _ _ _ hr)
    obtain ⟨b,hb,_⟩ := amplitude_exists w hj hl hs (axis _ _ _ hs)
    obtain ⟨c,hc,_⟩ := amplitude_exists w hi hl ht (axis _ _ _ ht)
    obtain ⟨d,hd,_⟩ := amplitude_exists w hj hk hu (axis _ _ _ hu)
    obtain ⟨_,_,_,_,hr',hs',ht',hu',iff⟩ := compare ha hb hc hd
    exact ⟨a,b,c,d,ha,hb,hc,hd,iff.mpr (fraction_change w (single _ _ _ _ hr hr')
      (single _ _ _ _ hs hs') (single _ _ _ _ ht ht') (single _ _ _ _ hu hu') h)⟩
  rintro ⟨a,b,c,d,ha,hb,hc,hd,h⟩
  obtain ⟨r,s,t,u,hr,hs,ht,hu,iff⟩ := compare ha hb hc hd
  exact ⟨r,s,t,u,hr,hs,ht,hu,iff.mp h⟩

variable {i j k r s t u v m : X}

/-- If the three entries of a second packet are obtained by diagonal
    congruence, its ordered product differs by a positive factor. -/
theorem triangle_phase (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (ni : ¬ SameRow Q i o) (nj : ¬ SameRow Q j o) (nk : ¬ SameRow Q k o)
    (first : EntryScale Q e o i j a r) (second : EntryScale Q e o j k b s)
    (third : EntryScale Q e o k i c t) (rc : Aligned Q e c)
    (ab : am_mul Q e o a b u) (uc : am_mul Q e o u c m)
    (rs : am_mul Q e o r s v) (vt : am_mul Q e o v t n) :
    ∃ d, ro_positive Q e o d ∧ am_mul Q e o m d n ∧
      ∀ p, EndpointPhase Q e o m p ↔ EndpointPhase Q e o n p := by
  have norm {g h l : X} (ng : ¬ SameRow Q g o) (gh : am_star Q e o g h)
      (prod : am_mul Q e o g h l) : ro_positive Q e o l :=
    ⟨rr_norm w gh prod,fun z => ng ((norm_zero w ⟨h,gh,prod⟩).mp z)⟩
  obtain ⟨j',x,jj,ij,xa⟩ := first
  obtain ⟨k',y,kk,jk,yb⟩ := second
  obtain ⟨i',z,ii,ki,zc⟩ := third
  have ri' := am_star_axis w (am_star_rev w ii)
  have rj' := am_star_axis w (am_star_rev w jj)
  have rk' := am_star_axis w (am_star_rev w kk)
  obtain ⟨_,di,_⟩ := am_total w (ad_axis w ij) i'
  obtain ⟨_,dj,_⟩ := am_total w (ad_axis w jk) j'
  obtain ⟨_,dk,_⟩ := am_total w (ad_axis w ki) k'
  obtain ⟨h,ik,_⟩ := am_total w (ad_axis w ij) k'
  obtain ⟨_,xy,_⟩ := am_total w (ad_axis w xa) y
  have hy := aq_quad w ij (aq_comm w jk rk') ik (aq_comm w dj rj') xy
  obtain ⟨l,hz,_⟩ := am_total w (ad_axis w hy) z
  have il := aq_quad w ik (aq_comm w ki ri') di (aq_comm w dk rk') hz
  have pl := ro_times w (norm ni ii di) (norm nk kk dk) il
  have rj := am_closed w dj rj'
  obtain ⟨d,jl,_⟩ := am_total w rj l
  have pd := ro_times w (norm nj jj dj) pl jl
  have xyz := am_compose w (aq_comm w hy rj) hz jl
  have dm := aq_quad w (aq_quad w xa yb xy ab rs) zc xyz uc vt
  have md := aq_comm w dm (am_closed w uc rc)
  exact ⟨d,pd,md,fun _ => positive_phase w pin pd md⟩

#print axioms positive_phase
#print axioms normalized_phase
#print axioms normalized_cross
#print axioms triangle_phase
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
