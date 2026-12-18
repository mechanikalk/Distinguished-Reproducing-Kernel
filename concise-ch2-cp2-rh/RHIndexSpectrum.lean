import RHIndexPair

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b d t : X}
variable {ι : Type} {I : ι → Prop} {H : (ι → X → Prop) → X → Prop}
variable {u' : ι → X → Prop} {u v u1 v1 : ι → X}

/-- A finite sum of readings fixed by the involution is itself fixed. -/
theorem index_fixed (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (h : H u' t) (fixed : ∀ i z, I i → u' i z → am_star Q e o z z) :
    am_star Q e o t t := by
  refine sum (fun S F => (∀ i z, S i → u' i z → am_star Q e o z z) →
    ∀ z, F u' z → am_star Q e o z z) ?_ ?_ fixed t h
  · intro _ z hz
    cases hz
    exact am_star_zero
  rintro S F i ih _ all z ⟨x,y,hx,hy,add⟩
  exact ap_star_add w (ih (fun j r hj => all j r (.inl hj)) x hx)
    (all i y (.inr rfl) hy) add add

/-- A Hermitian table has real trace over any enumerated packet of labels. -/
theorem index_trace_real (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    {T : ι → ι → X → Prop} (h : H (fun i => T i i) t)
    (herm : ∀ i j x y, I i → I j → T i j x → T j i y → am_star Q e o x y) :
    am_star Q e o t t :=
  index_fixed w sum h (fun i z hi hz => herm i i z z hi hi hz hz)

/-- A nonzero total supplies a label at which both scalar actions can be read. -/
theorem index_live_label (sum : IndexSum Q o I H) (h : H u' d)
    (nd : ¬ SameRow Q d o) : ∃ i, I i := by
  refine sum (fun S F => F u' d → ∃ i, S i) ?_ ?_ h
  · intro hd
    change d = o at hd
    subst d
    exact (nd am_refl).elim
  exact fun _ _ i _ _ _ => ⟨i,.inr rfl⟩

/-- Two eigenvectors of adjoint actions can have nonzero pairing only
    when their eigenvalues are conjugates. -/
theorem index_eigen_conjugate (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (sum : IndexSum Q o I H) (h : IndexPair Q e o H u v d) (nd : ¬ SameRow Q d o)
    (sm : ∀ i, I i → am_mul Q e o a (u i) (u1 i))
    (sn : ∀ i, I i → am_mul Q e o b (v i) (v1 i))
    (adj : ∀ t, IndexPair Q e o H u1 v t ↔ IndexPair Q e o H u v1 t) :
    am_star Q e o b a := by
  have pair := h
  unfold IndexPair at pair
  obtain ⟨i,hi⟩ := index_live_label sum pair nd
  obtain ⟨c,rc,bc,_⟩ := am_star_total w (ad_axis w (sn i hi))
  obtain ⟨x,ad,_⟩ := am_total w (ad_axis w (sm i hi)) d
  obtain ⟨y,cd,_⟩ := am_total w rc d
  have left := (adj x).mp (index_pair_first w pin sum h sm ad)
  have right := index_pair_second w pin sum h bc sn cd
  have rd := index_pair_axis w sum h
  exact am_star_move w bc am_refl ((am_cancel w nd (aq_comm w cd rd) (aq_comm w ad rd)).mpr
    (index_pair_single w sum right left))

/-- For one nonzero vector, positivity supplies the nonzero pairing. -/
theorem index_real_eigen (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (sum : IndexSum Q o I H) (diag : IndexPair Q e o H u u d)
    (nz : ∃ i, I i ∧ ¬ SameRow Q (u i) o)
    (sm : ∀ i, I i → am_mul Q e o a (u i) (v i))
    (adj : ∀ t, IndexPair Q e o H v u t ↔ IndexPair Q e o H u v t) :
    am_star Q e o a a :=
  index_eigen_conjugate w pin sum diag (index_pair_pos w sum diag nz).2 sm sm adj

/-- Once the second eigenvalue is real, a distinct first eigenvalue
    forces orthogonality. No normalization of either vector is used. -/
theorem index_orthogonal (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (sum : IndexSum Q o I H) (h : IndexPair Q e o H u v d)
    (sm : ∀ i, I i → am_mul Q e o a (u i) (u1 i))
    (sn : ∀ i, I i → am_mul Q e o b (v i) (v1 i))
    (adj : ∀ t, IndexPair Q e o H u1 v t ↔ IndexPair Q e o H u v1 t)
    (bb : am_star Q e o b b) (ne : ¬ SameRow Q a b) : SameRow Q d o := by
  rcases ro_cases w d with z|nd
  · exact z
  have ba := index_eigen_conjugate w pin sum h nd sm sn adj
  exact (ne (am_star_congr w ba bb am_refl)).elim

#print axioms index_fixed
#print axioms index_trace_real
#print axioms index_live_label
#print axioms index_eigen_conjugate
#print axioms index_real_eigen
#print axioms index_orthogonal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
