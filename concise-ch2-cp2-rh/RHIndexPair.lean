import RHIndexSum

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b t x y : X}
variable {ι : Type} {I : ι → Prop} {H : (ι → X → Prop) → X → Prop}
variable {u v u1 v1 : ι → X}

/-- The label-space Hermitian form sums the conjugate products with the
    summation graph of the given enumeration. -/
def IndexPair (Q : X → X → Prop) (e o : X) {ι : Type}
    (H : (ι → X → Prop) → X → Prop) (u v : ι → X) (t : X) :=
  H (fun i a => ∃ b, am_star Q e o (v i) b ∧ am_mul Q e o (u i) b a) t

theorem index_pair_total (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (ru : ∀ i, I i → Aligned Q e (u i)) (rv : ∀ i, I i → Aligned Q e (v i)) :
    ∃ t, IndexPair Q e o H u v t := by
  unfold IndexPair
  refine index_total w sum ?_
  intro i hi
  obtain ⟨b,_,vb,_⟩ := am_star_total w (rv i hi)
  obtain ⟨a,ub,_⟩ := am_total w (ru i hi) b
  exact ⟨a,b,vb,ub⟩

theorem index_pair_axis (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (h : IndexPair Q e o H u v t) : Aligned Q e t := by
  unfold IndexPair at h
  refine index_axis w sum ?_ h
  rintro i c _ ⟨_,vp,up⟩
  exact am_closed w up (am_star_axis w (am_star_rev w vp))

theorem index_pair_single (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (h : IndexPair Q e o H u v x) (g : IndexPair Q e o H u v y) :
    SameRow Q x y := by
  unfold IndexPair at h g
  refine index_single w sum ?_ h g
  rintro i a b _ ⟨_,vp,up⟩ ⟨_,vq,uq⟩
  exact am_congr w up uq am_refl (am_star_congr w vp vq am_refl)

/-- A diagonal reading vanishes exactly when every included coordinate
    vanishes. This also handles the empty packet. -/
theorem index_pair_diag (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (h : IndexPair Q e o H u u t) :
    ro_real_square Q e o t ∧ (SameRow Q t o ↔ ∀ i, I i → SameRow Q (u i) o) := by
  refine sum (fun S F => ∀ z, IndexPair Q e o F u u z →
    ro_real_square Q e o z ∧ (SameRow Q z o ↔ ∀ i, S i → SameRow Q (u i) o)) ?_ ?_ t h
  · intro z hz
    change z = o at hz
    subst z
    exact ⟨ro_zero,fun _ _ hi => hi.elim,fun _ => am_refl⟩
  intro S F j ih _ z hz
  obtain ⟨p,q,prev,term,add⟩ := hz
  obtain ⟨np,zero⟩ := ih p prev
  have nq : ro_real_square Q e o q := by
    obtain ⟨_,star,mul⟩ := term
    exact rr_norm w star mul
  have last := norm_zero w (x:=u j) (a:=q) term
  refine ⟨ro_add w np nq add,?_,?_⟩
  · intro zz i hi
    have split := ro_proper w np nq ((ag_rows w am_refl am_refl zz).mp add)
    rcases hi with old|rfl
    · exact zero.mp split.1 i old
    exact last.mp split.2
  intro all
  have po := zero.mpr (fun i hi => all i (.inl hi))
  have qo := last.mpr (all j (.inr rfl))
  exact (an_group w).single ((ag_rows w po qo am_refl).mp add)
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1

theorem index_pair_pos (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (h : IndexPair Q e o H u u t) (nz : ∃ i, I i ∧ ¬ SameRow Q (u i) o) :
    ro_positive Q e o t := by
  obtain ⟨sq,zero⟩ := index_pair_diag w sum h
  obtain ⟨i,hi,live⟩ := nz
  exact ⟨sq,fun z => live (zero.mp z i hi)⟩

theorem index_pair_first (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (sum : IndexSum Q o I H) (h : IndexPair Q e o H u v x)
    (sm : ∀ i, I i → am_mul Q e o a (u i) (u1 i)) (ax : am_mul Q e o a x y) :
    IndexPair Q e o H u1 v y := by
  unfold IndexPair at h ⊢
  refine index_mul w pin sum h ax ?_
  rintro i c d hi ⟨p,vp,up⟩ ac
  exact ⟨p,vp,am_compose w (sm i hi) up ac⟩

theorem index_pair_second (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (sum : IndexSum Q o I H) (h : IndexPair Q e o H u v x)
    (ab : am_star Q e o a b) (sm : ∀ i, I i → am_mul Q e o a (v i) (v1 i))
    (bx : am_mul Q e o b x y) : IndexPair Q e o H u v1 y := by
  unfold IndexPair at h ⊢
  refine index_mul w pin sum h bx ?_
  rintro i c d hi ⟨p,vp,up⟩ bc
  obtain ⟨q,bp,_⟩ := am_total w (ad_axis w bx) p
  have pu := aq_comm w up (am_star_axis w (am_star_rev w vp))
  exact ⟨q,ac_star_product w ab vp (sm i hi) bp,aq_comm w (am_compose w bp pu bc) (ad_axis w up)⟩

#print axioms IndexPair
#print axioms index_pair_total
#print axioms index_pair_axis
#print axioms index_pair_single
#print axioms index_pair_diag
#print axioms index_pair_pos
#print axioms index_pair_first
#print axioms index_pair_second
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
