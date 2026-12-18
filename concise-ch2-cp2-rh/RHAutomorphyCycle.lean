import RHChartReturn
import RHCycleLaws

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
variable {C : ι → X × X} {Y Z' : ι → X}

/-- The four slots may coincide. Only the output lifts need to be
    aligned, and each of the four scale witnesses is local. -/
theorem automorphy_gram (w : rw_marked Q e o f M D P)
    (rb : ∀ i, Aligned Q e (B i).1)
    (scale : ∀ i, ∃ l, ¬ SameRow Q l o ∧ hs_smul Q e o l (B i) (C i))
    (agree : ∀ i j r, hs_form Q e o sign (A i) (A j) r ↔ hs_form Q e o sign (C i) (C j) r)
    (α β γ δ : ι) :
    GramCross Q e o sign (A α) (A β) (A γ) (A δ) r ↔
    GramCross Q e o sign (B α) (B β) (B γ) (B δ) r := by
  obtain ⟨_,na,pa⟩ := scale α
  obtain ⟨_,nb,pb⟩ := scale β
  obtain ⟨_,nc,pc⟩ := scale γ
  obtain ⟨_,nd,pd⟩ := scale δ
  refine Iff.trans ?_ (gram_scale w (rb α) (rb β) (rb γ) (rb δ) na nb nc nd pa pb pc pd).symm
  constructor
  · rintro ⟨a,b,c,d,ac,bd,ad,bc,h⟩
    exact ⟨a,b,c,d,(agree α γ _).mp ac,(agree β δ _).mp bd,
      (agree α δ _).mp ad,(agree β γ _).mp bc,h⟩
  rintro ⟨a,b,c,d,ac,bd,ad,bc,h⟩
  exact ⟨a,b,c,d,(agree α γ _).mpr ac,(agree β δ _).mpr bd,
    (agree α δ _).mpr ad,(agree β γ _).mpr bc,h⟩

theorem automorphy_word (path : EdgeWord Q e o α β F)
    (agree : ∀ i j r, U i j r ↔ V i j r) : F U x ↔ F V x := by
  refine path (fun _ _ G => ∀ x, G U x ↔ G V x) agree ?_ x
  intro _ i j G ih z
  constructor
  · rintro ⟨p,q,a,b,pq⟩
    exact ⟨p,q,(ih _).mp a,(agree i j _).mp b,pq⟩
  rintro ⟨p,q,a,b,pq⟩
  exact ⟨p,q,(ih _).mpr a,(agree i j _).mpr b,pq⟩

/-- For the phase comparison the original nonzero-edge convention is
    retained. No diagonal positivity or affine normalization is required. -/
theorem automorphy_cycle (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (path : EdgeWord Q e o α α F)
    (scale : ∀ i, ∃ l, ¬ SameRow Q l o ∧ hs_smul Q e o l (B i) (C i))
    (agree : ∀ i j r, hs_form Q e o sign (A i) (A j) r ↔ hs_form Q e o sign (C i) (C j) r) :
    CycleProduct Q e o sign A F x ↔ CycleProduct Q e o sign B F x := by
  refine Iff.trans ?_ (cycle_scale w pin path scale).symm
  refine automorphy_word (U:=fun i j => CycleEdge Q e o sign (A i) (A j))
    (V:=fun i j => CycleEdge Q e o sign (C i) (C j)) path ?_
  intro i j r
  constructor
  · rintro ⟨d,a,ii,ij,rest⟩
    exact ⟨d,a,(agree i i _).mp ii,(agree i j _).mp ij,rest⟩
  rintro ⟨d,a,ii,ij,rest⟩
  exact ⟨d,a,(agree i i _).mpr ii,(agree i j _).mpr ij,rest⟩

/-- Normalize by the outgoing diagonal alone, retaining mixed zeros. -/
def OutgoingRatio (Q : X → X → Prop) (e o : X) {ι : Type}
    (U : ι → ι → X → Prop) (α β : ι) (x : X) :=
  ∃ d a, U α α d ∧ U α β a ∧ ¬ SameRow Q d o ∧ am_mul Q e o x d a

theorem automorphy_ratio (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (path : EdgeWord Q e o α α F)
    (axis : ∀ i j a, U i j a → Aligned Q e a)
    (single : ∀ i j a b, U i j a → U i j b → SameRow Q a b)
    (total : ∀ i j, ∃ a, U i j a)
    (pos : ∀ i, ∃ d, U i i d ∧ ro_positive Q e o d) :
    ∃ a, F (OutgoingRatio Q e o U) a ∧ Aligned Q e a ∧
      ∀ x, F (Amplitude Q e o U) x ↔ x = a := by
  let D' := fun i (_ : ι) => U i i
  have ratios : ∀ i j, ∃ t, OutgoingRatio Q e o U i j t ∧ Aligned Q e t := by
    intro i j
    obtain ⟨d,hd,pd⟩ := pos i
    obtain ⟨a,ha⟩ := total i j
    obtain ⟨t,td⟩ := ap_divide w (axis _ _ _ hd) (axis _ _ _ ha) pd.2
    exact ⟨t,⟨d,a,hd,ha,pd.2,td⟩,ad_axis w td⟩
  obtain ⟨a,ha,ra⟩ := word_total w path ratios
  obtain ⟨d,hd,rd⟩ := word_total (U:=D') w path (by
    intro i j
    obtain ⟨d,h,_⟩ := pos i
    exact ⟨d,h,axis _ _ _ h⟩)
  obtain ⟨_,_,n,ad,hn⟩ := word_zip (U:=OutgoingRatio Q e o U) (V:=D') (Z:=U) w path (by
    rintro i j r s ⟨_,t,hg,ht,_,rg⟩ hs
    exact ⟨ad_axis w rg,axis _ _ _ hs,t,am_move w rg am_refl (single _ _ _ _ hg hs) am_refl,ht⟩) ha hd
  obtain ⟨_,_,_,_,nd⟩ := root_product w pin path single pos hd
  refine ⟨a,ha,ra,?_⟩
  intro x
  refine (normalized_word w pin path axis single pos hn hd).trans ?_
  constructor
  · intro xd
    exact pin (rw_exact pin ra) ((am_cancel w nd (aq_comm w xd rd) (aq_comm w ad rd)).mpr am_refl)
  intro eq
  cases eq
  exact ad

/-- Closed amplitudes descend on the whole positive-diagonal domain,
    even if a mixed comparison vanishes. -/
theorem automorphy_normalized (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (path : EdgeWord Q e o α α F)
    (ra : ∀ i, Aligned Q e (A i).1) (rb : ∀ i, Aligned Q e (B i).1)
    (pa : ∀ i, ∃ d, hs_form Q e o sign (A i) (A i) d ∧ ro_positive Q e o d)
    (pb : ∀ i, ∃ d, hs_form Q e o sign (B i) (B i) d ∧ ro_positive Q e o d)
    (scale : ∀ i, ∃ l, ¬ SameRow Q l o ∧ hs_smul Q e o l (B i) (C i))
    (agree : ∀ i j r, hs_form Q e o sign (A i) (A j) r ↔ hs_form Q e o sign (C i) (C j) r) :
    ∃ a, ∀ x,
      (F (Amplitude Q e o (fun i j => hs_form Q e o sign (A i) (A j))) x ↔ x = a) ∧
      (F (Amplitude Q e o (fun i j => hs_form Q e o sign (B i) (B j))) x ↔ x = a) := by
  let U' := fun i j => hs_form Q e o sign (A i) (A j)
  let V' := fun i j => hs_form Q e o sign (B i) (B j)
  obtain ⟨x,hx,_,one⟩ := automorphy_ratio (U:=U') w pin path (fun _ _ _ => hs_axis w)
    (fun _ _ _ _ => hs_unique w) (fun i j => hs_total w sign (ra i) (ra j) (A i).2 (A j).2) pa
  obtain ⟨y,hy,ry,two⟩ := automorphy_ratio (U:=V') w pin path (fun _ _ _ => hs_axis w)
    (fun _ _ _ _ => hs_unique w) (fun i j => hs_total w sign (rb i) (rb j) (B i).2 (B j).2) pb
  let W' := fun i p => ∃ l, ¬ SameRow Q l o ∧ hs_smul Q e o l (B i) (C i) ∧ am_star Q e o l p
  have weights : ∀ i, ∃ p, W' i p ∧ ¬ SameRow Q p o := by
    intro i
    obtain ⟨l,nl,bc⟩ := scale i
    obtain ⟨p,_,lp,_⟩ := am_star_total w (ad_axis w bc.1)
    exact ⟨p,⟨l,nl,bc,lp⟩,fun h => nl ((aq_star_zero w lp).mp h)⟩
  have xy : x = y := by
    refine pin (rw_exact pin ry) (closed_telescope (U:=OutgoingRatio Q e o U')
      (V:=OutgoingRatio Q e o V') w path weights ?_ hx hy)
    rintro i j a b ⟨u,v,uu,uv,_,au⟩ ⟨d,r,dd,dr,nd,bd⟩ p q ⟨_,nl,li,lp⟩ ⟨_,_,lj,lq⟩
    obtain ⟨_,lm,_⟩ := am_total w (ad_axis w li.1) p
    obtain ⟨_,ln,_⟩ := am_total w (ad_axis w li.1) q
    obtain ⟨_,md,ii⟩ := gram_factor w dd li li lp lm
    obtain ⟨_,nr,ij⟩ := gram_factor w dr li lj lq ln
    have au' := am_move w au am_refl (hs_unique w ((agree i i _).mp uu) ii)
      (hs_unique w ((agree i j _).mp uv) ij)
    exact outgoing_factor w nl nd (hs_axis w dd) (am_star_axis w (am_star_rev w lp))
      (am_star_axis w (am_star_rev w lq)) lm ln md nr bd au'
  cases xy
  exact ⟨x,fun t => ⟨one t,two t⟩⟩

/-- Substitute a vertex family directly into the word, preserving both
    endpoints and every intermediate occurrence, including repeats. -/
theorem automorphy_relabel (path : EdgeWord Q e o α β F) (Y : ι → X) :
    EdgeWord Q e o (Y α) (Y β) (fun K => F (fun i j => K (Y i) (Y j))) := by
  refine path (fun i j G => EdgeWord Q e o (Y i) (Y j) (fun K => G (fun i j => K (Y i) (Y j))))
    (fun _ _ => word_edge) ?_
  intro _ _ z _ ih
  exact word_snoc (γ:=Y z) ih

theorem automorphy_weight (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (path : EdgeWord Q e o α α F)
    (single : ∀ i j a b, K i j a → K i j b → SameRow Q a b)
    (old : F (fun i j => Amplitude Q e o K (Y i) (Y j)) a)
    (new : F (fun i j => Amplitude Q e o K (Z' i) (Z' j)) a)
    (ck : rc_count Q e o k) :
    F (fun i j => Amplitude Q e o (WeightAt Q e o K k) (Y i) (Y j)) x ↔
    F (fun i j => Amplitude Q e o (WeightAt Q e o K k) (Z' i) (Z' j)) x := by
  obtain ⟨b,hb,ab,ub⟩ := weight_word w pin single (automorphy_relabel path Y) ck old
  obtain ⟨c,hc,ac,uc⟩ := weight_word w pin single (automorphy_relabel path Z') ck new
  have bc := pin (rw_exact pin (rpow_axis w ac)) (rpow_congr w ab ac am_refl am_refl)
  cases bc
  constructor
  · intro h
    cases ub x h
    exact hc
  intro h
  cases uc x h
  exact hb

theorem automorphy_compact (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (path : EdgeWord Q e o α α F)
    (scale : ∀ i, ∃ l, ¬ SameRow Q l o ∧ hs_smul Q e o l (e,Z' i) (C i))
    (agree : ∀ i j r, hs_pair Q e o true e (Y i) e (Y j) r ↔ hs_form Q e o true (C i) (C j) r)
    (ck : rc_count Q e o k) :
    F (fun i j => Amplitude Q e o (WeightAt Q e o (fun a b => hs_pair Q e o true e a e b) k)
      (Y i) (Y j)) x ↔
    F (fun i j => Amplitude Q e o (WeightAt Q e o (fun a b => hs_pair Q e o true e a e b) k)
      (Z' i) (Z' j)) x := by
  have pos (z : X) : ∃ d, hs_pair Q e o true e z e z d ∧ ro_positive Q e o d := by
    obtain ⟨d,h⟩ := hs_total w true am_unit am_unit z z
    exact ⟨d,h,compact_positive w h⟩
  obtain ⟨a,all⟩ := automorphy_normalized (A:=fun i => (e,Y i)) (B:=fun i => (e,Z' i))
    w pin path (fun _ => am_unit) (fun _ => am_unit) (fun i => pos (Y i))
    (fun i => pos (Z' i)) scale agree
  exact automorphy_weight (Y:=Y) (Z':=Z') (K:=fun u v => hs_pair Q e o true e u e v)
    w pin path (fun _ _ _ _ => hs_unique w) ((all a).1.mpr rfl) ((all a).2.mpr rfl) ck

/-- In the open ball each base amplitude has a true reciprocal. The
    product of these reciprocals inverts the entire word. -/
theorem automorphy_inverse (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (path : EdgeWord Q e o α β F) (ball : ∀ i, rball Q e o (Y i))
    (word : F (fun i j => Amplitude Q e o (fun u v => hs_pair Q e o false e u e v)
      (Y i) (Y j)) a) :
    ∃ b, F (fun i j => Amplitude Q e o (InverseEntry Q e o) (Y i) (Y j)) b ∧
      am_mul Q e o a b e := by
  let K' := fun u v => hs_pair Q e o false e u e v
  refine word_map (U:=fun i j => Amplitude Q e o K' (Y i) (Y j))
    (V:=fun i j => Amplitude Q e o (InverseEntry Q e o) (Y i) (Y j)) path
    (fun _ _ u v => am_mul Q e o u v e) ?_ ?_ word
  · intro i j u h
    obtain ⟨_,_,v,b,_,_,hv,_,hb,vb,_⟩ :=
      (tower_bases w pin (Y i) (Y j)).2 (ball i) (ball j)
    have uv := amplitude_unique (K:=K') w pin (fun _ _ _ _ => hs_unique w) h hv
    cases uv
    exact ⟨b,hb,vb⟩
  intro _ _ _ u v r s z uv rs ur
  obtain ⟨t,vs,_⟩ := am_total w (ad_axis w (am_reverse w uv)) s
  exact ⟨t,vs,aq_quad w uv rs ur vs am_one_left⟩

theorem automorphy_partner (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (path : EdgeWord Q e o α α F)
    (scale : ∀ i, ∃ l, ¬ SameRow Q l o ∧ hs_smul Q e o l (e,Z' i) (C i))
    (agree : ∀ i j r, hs_pair Q e o false e (Y i) e (Y j) r ↔ hs_form Q e o false (C i) (C j) r)
    (ball : ∀ i, rball Q e o (Y i)) (ball' : ∀ i, rball Q e o (Z' i))
    (ck : rc_count Q e o k) :
    F (fun i j => Amplitude Q e o (WeightAt Q e o (InverseEntry Q e o) k) (Y i) (Y j)) x ↔
    F (fun i j => Amplitude Q e o (WeightAt Q e o (InverseEntry Q e o) k) (Z' i) (Z' j)) x := by
  have pos (z : X) (bz : rball Q e o z) :
      ∃ d, hs_pair Q e o false e z e z d ∧ ro_positive Q e o d := by
    obtain ⟨d,h⟩ := hs_total w false am_unit am_unit z z
    exact ⟨d,h,(hs_ball w h).mp bz⟩
  obtain ⟨a,all⟩ := automorphy_normalized (A:=fun i => (e,Y i)) (B:=fun i => (e,Z' i))
    w pin path (fun _ => am_unit) (fun _ => am_unit) (fun i => pos _ (ball i))
    (fun i => pos _ (ball' i)) scale agree
  obtain ⟨b,hb,ab⟩ := automorphy_inverse w pin path ball ((all a).1.mpr rfl)
  obtain ⟨c,hc,ac⟩ := automorphy_inverse w pin path ball' ((all a).2.mpr rfl)
  have na := fun z => am_one_live w ((am_zero w ab).mpr (.inl z))
  have bc := pin (rw_exact pin (ad_axis w (am_reverse w ac))) ((am_cancel w na ab ac).mpr am_refl)
  cases bc
  exact automorphy_weight (Y:=Y) (Z':=Z') (K:=InverseEntry Q e o)
    w pin path (fun _ _ _ _ => inverse_entry_single w) hb hc ck

#print axioms automorphy_gram
#print axioms automorphy_word
#print axioms automorphy_cycle
#print axioms OutgoingRatio
#print axioms automorphy_ratio
#print axioms automorphy_normalized
#print axioms automorphy_relabel
#print axioms automorphy_weight
#print axioms automorphy_compact
#print axioms automorphy_inverse
#print axioms automorphy_partner
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
