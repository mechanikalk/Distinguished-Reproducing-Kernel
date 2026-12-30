import RHBiSum
import RHSpectralFourth


set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C U V W : X × X} {R S T Z : X × X × X}
variable {ι : Type} {I : ι → Prop} {H : (ι → X → Prop) → X → Prop}
variable {Y : ι → X × X} {N : ι → ι → X} {u₁ u₂ u₃ u₄ : ι → X}

/-- For any eigenvector, the finite sum of squares is strictly
    positive. This also rules out eigenvectors on the empty packet. -/
theorem spectral_norm (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (eig : GramEigen Q e o sign I H Y c u₁) :
    ∃ d, IndexPair Q e o H u₁ u₁ d ∧ ro_positive Q e o d ∧ (∃ i, I i) ∧ Aligned Q e c := by
  obtain ⟨d,pair⟩ := index_pair_total w sum eig.1 eig.1
  obtain ⟨sq,zero⟩ := index_pair_diag w sum pair
  have nd : ¬ SameRow Q d o := fun r => eig.2.1 (zero.mp r)
  have total := pair
  unfold IndexPair at total
  obtain ⟨i,hi⟩ := index_live_label sum total nd
  obtain ⟨_,_,mul⟩ := eig.2.2 i hi
  exact ⟨d,pair,⟨sq,nd⟩,⟨i,hi⟩,ad_axis w mul⟩

theorem spectral_eigen_scale (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (eig : GramEigen Q e o sign I H Y c u₁) (pair : IndexPair Q e o H u₁ u₂ d)
    (cd : am_mul Q e o c d t) : GramMixed Q e o sign H Y u₁ u₂ t := by
  obtain ⟨_,_,_,⟨_,hi⟩,_⟩ := spectral_norm w sum eig
  unfold IndexPair at pair
  unfold GramMixed
  refine bi_sum_scale w sum hi pair cd ?_
  rintro i _ _ hj ⟨b,vb,ub⟩ m
  obtain ⟨a,read,ci⟩ := eig.2.2 i hj
  exact ⟨a,b,read,vb,am_compose w ci ub m⟩

/-- Cancelling a positive squared norm proves reality for both signs. -/
theorem spectral_eigen (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (ry : ∀ i, I i → Aligned Q e (Y i).1)
    (eig : GramEigen Q e o sign I H Y c u₁) :
    am_star Q e o c c ∧
    ∃ d t, IndexPair Q e o H u₁ u₁ d ∧ ro_positive Q e o d ∧
      am_mul Q e o c d t ∧ GramMixed Q e o sign H Y u₁ u₁ t := by
  obtain ⟨d,pair,pos,_,rc⟩ := spectral_norm w sum eig
  obtain ⟨t,m,_⟩ := am_total w rc d
  have mix := spectral_eigen_scale w sum eig pair m
  refine ⟨?_,d,t,pair,pos,m,mix⟩
  have st := ro_self w pos.1
  have rd := am_star_axis w st
  obtain ⟨b,rb,cb,_⟩ := am_star_total w rc
  obtain ⟨_,bd,_⟩ := am_total w rb d
  have eq := am_star_congr w (ac_star_product w cb st m bd)
    (spectral_selfadjoint w sum ry eig.1 eig.1 mix mix) am_refl
  exact am_star_move w cb am_refl ((am_cancel w pos.2 (aq_comm w bd rd) (aq_comm w m rd)).mpr eq)

theorem spectral_inner_swap (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (uv : IndexPair Q e o H u₁ u₂ a) (vu : IndexPair Q e o H u₂ u₁ b) :
    am_star Q e o a b := by
  unfold IndexPair at uv vu
  refine index_sum_star w sum uv vu ?_
  rintro i _ _ _ ⟨_,v,z⟩ ⟨_,u,t⟩
  exact ac_star_product w u (am_star_rev w v) z (aq_comm w t (am_star_axis w (am_star_rev w u)))

theorem spectral_orthogonal (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (ry : ∀ i, I i → Aligned Q e (Y i).1)
    (eig : GramEigen Q e o sign I H Y c u₁) (other : GramEigen Q e o sign I H Y b u₂)
    (ne : ¬ SameRow Q c b) : IndexPair Q e o H u₁ u₂ o := by
  obtain ⟨x,uv⟩ := index_pair_total w sum eig.1 other.1
  obtain ⟨y,vu⟩ := index_pair_total w sum other.1 eig.1
  rcases hs_row_cases w x o with z|nz
  · unfold IndexPair at uv ⊢
    exact packet_zero w sum uv z
  have cc := (spectral_eigen w sum ry eig).1
  have bb := (spectral_eigen w sum ry other).1
  have xy := spectral_inner_swap w sum uv vu
  obtain ⟨_,cx,_⟩ := am_total w (am_star_axis w cc) x
  obtain ⟨_,by',_⟩ := am_total w (am_star_axis w bb) y
  obtain ⟨_,bx,_⟩ := am_total w (am_star_axis w bb) x
  have adj := spectral_selfadjoint w sum ry other.1 eig.1
    (spectral_eigen_scale w sum other vu by') (spectral_eigen_scale w sum eig uv cx)
  have eq := am_star_congr w adj (ac_star_product w bb (am_star_rev w xy) by' bx) am_refl
  have rx := am_star_axis w xy
  exact (ne ((am_cancel w nz (aq_comm w cx rx) (aq_comm w bx rx)).mpr eq)).elim

#print axioms spectral_norm
#print axioms spectral_eigen_scale
#print axioms spectral_eigen
#print axioms spectral_inner_swap
#print axioms spectral_orthogonal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
