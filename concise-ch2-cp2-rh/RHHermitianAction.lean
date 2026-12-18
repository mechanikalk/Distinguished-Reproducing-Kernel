import RHIndexMatrix
import RHIndexSpectrum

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
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}

variable {ι : Type} {I : ι → Prop} {H : (ι → X → Prop) → X → Prop}
variable {u' v' : ι → X → Prop} {u₁ v₁ u₂ v₂ : ι → X} {N : ι → ι → X}

theorem matrix_left (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (sum : IndexSum Q o I H) (entry : HermitianEntries Q e o I N)
    (act : IndexAction Q e o I H N u₁ u₂) (h : IndexPair Q e o H u₂ v₁ x) :
    H (fun i => H (MatrixTerm Q e o N u₁ v₁ i)) x := by
  unfold IndexPair at h
  refine index_map sum h ?_
  rintro i r hi ⟨b,vb,ub⟩
  refine index_mul w pin sum (act i hi) (aq_comm w ub (am_star_axis w (am_star_rev w vb))) ?_
  intro j p z hj up bp
  exact ⟨p,b,up,vb,aq_comm w bp (am_closed w up (am_star_axis w (entry i j hi hj)))⟩

theorem matrix_right (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (sum : IndexSum Q o I H) (entry : HermitianEntries Q e o I N)
    (rv : ∀ i, I i → Aligned Q e (v₁ i))
    (act : IndexAction Q e o I H N v₁ v₂) (h : IndexPair Q e o H u₁ v₂ x) :
    H (fun i => H (MatrixTerm Q e o N u₁ v₁ i)) x := by
  unfold IndexPair at h
  apply (index_exchange (U:=MatrixTerm Q e o N u₁ v₁) w pin sum sum).mpr
  refine index_map sum h ?_
  rintro j r hj ⟨a,va,ua⟩
  have conj : H (fun i t => ∃ b, am_star Q e o (v₁ i) b ∧ am_mul Q e o (N i j) b t) a := by
    refine index_star w pin sum (act j hj) va ?_ ?_
    · intro i _ hi ip
      exact am_closed w ip (am_star_axis w (entry j i hj hi))
    intro i c d hi vc cd
    obtain ⟨b,rb,vb,_⟩ := am_star_total w (rv i hi)
    exact ⟨b,vb,mul_star w (aq_comm w vc (am_star_axis w (entry j i hj hi))) (entry j i hj hi) vb cd⟩
  refine index_mul w pin sum conj ua ?_
  rintro i x y hi ⟨b,vb,nb⟩ xy
  obtain ⟨p,up,_⟩ := am_total w (ad_axis w ua) (N i j)
  exact ⟨p,b,up,vb,am_compose w up nb xy⟩

/-- The same finite sum computes either placement of the action.
    Hermiticity is a condition on entries alone. -/
theorem hermitian_action (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (sum : IndexSum Q o I H) (entry : HermitianEntries Q e o I N)
    (ru : ∀ i, I i → Aligned Q e (u₁ i)) (rv : ∀ i, I i → Aligned Q e (v₁ i))
    (au : IndexAction Q e o I H N u₁ u₂) (av : IndexAction Q e o I H N v₁ v₂) :
    IndexPair Q e o H u₂ v₁ t ↔ IndexPair Q e o H u₁ v₂ t := by
  have eq {x y : X} (one : IndexPair Q e o H u₂ v₁ x) (two : IndexPair Q e o H u₁ v₂ y) :
      x = y := by
    have left := matrix_left w pin sum entry au one
    have right := matrix_right w pin sum entry rv av two
    apply pin (rw_exact pin (index_pair_axis w sum two))
    refine index_single (u':=fun i => H (MatrixTerm Q e o N u₁ v₁ i)) w sum ?_ left right
    intro i a b _ h g
    exact index_single (u':=MatrixTerm Q e o N u₁ v₁ i) w sum
      (fun _ _ _ _ p q => matrix_term_single w p q) h g
  constructor
  · intro h
    obtain ⟨y,g⟩ := index_pair_total w sum ru (index_action_axis w sum entry av)
    have xy := eq h g
    subst y
    exact g
  intro g
  obtain ⟨x,h⟩ := index_pair_total w sum (index_action_axis w sum entry au) rv
  have xy := eq h g
  subst x
  exact h

theorem hermitian_eigen (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (sum : IndexSum Q o I H) (entry : HermitianEntries Q e o I N)
    (ru : ∀ i, I i → Aligned Q e (u₁ i)) (nz : ∃ i, I i ∧ ¬ SameRow Q (u₁ i) o)
    (au : IndexAction Q e o I H N u₁ u₂) (sm : ∀ i, I i → am_mul Q e o a (u₁ i) (u₂ i)) :
    am_star Q e o a a := by
  obtain ⟨d,h⟩ := index_pair_total w sum ru ru
  exact index_real_eigen w pin sum h nz sm (fun _ => hermitian_action w pin sum entry ru ru au au)

theorem hermitian_orthogonal (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (sum : IndexSum Q o I H) (entry : HermitianEntries Q e o I N)
    (ru : ∀ i, I i → Aligned Q e (u₁ i)) (rv : ∀ i, I i → Aligned Q e (v₁ i))
    (au : IndexAction Q e o I H N u₁ u₂) (av : IndexAction Q e o I H N v₁ v₂)
    (sm : ∀ i, I i → am_mul Q e o a (u₁ i) (u₂ i)) (sn : ∀ i, I i → am_mul Q e o b (v₁ i) (v₂ i))
    (nv : ∃ i, I i ∧ ¬ SameRow Q (v₁ i) o) (ne : ¬ SameRow Q a b) :
    IndexPair Q e o H u₁ v₁ o := by
  obtain ⟨d,h⟩ := index_pair_total w sum ru rv
  have z := pin (rw_exact pin (am_null w)) (index_orthogonal w pin sum h sm sn
    (fun _ => hermitian_action w pin sum entry ru rv au av)
    (hermitian_eigen w pin sum entry rv nv av sn) ne)
  subst d
  exact h

#print axioms matrix_left
#print axioms matrix_right
#print axioms hermitian_action
#print axioms hermitian_eigen
#print axioms hermitian_orthogonal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
