import RHWeakString

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}

variable {A B C E G H I J N U V W Y Z : X}

variable {B₁ B₂ B₃ : X → X → X → Prop}
variable {ξ η μ ν α β γ δ : X}
variable {T T' : X → X → (X → X → X → Prop) → Prop}

/-- All choices of quotient on an immediate inclusion agree as rows,
    and each is an internal Gaussian prime. -/
theorem weak_quotient (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hq : Gaussian Q e o i q) (nq : ¬ SameRow Q q o)
    (cover : CoverStep Q e (Gaussian Q e o i) q b) (pq : am_mul Q e o p q b) :
    PrimeEquation Q e o i p ∧ ∀ r, am_mul Q e o r q b → SameRow Q r p := by
  have rq := gaussian_axis w hq
  have single : ∀ r, am_mul Q e o r q b → SameRow Q r p :=
    fun _ m => (am_cancel w nq (aq_comm w m rq) (aq_comm w pq rq)).mpr am_refl
  have eq : ∀ x, Gaussian Q e o i x ↔ Gaussian Q e o i x := fun _ => Iff.rfl
  obtain ⟨r,prime,rq'⟩ := (residual_prime_iff w hi eq hq nq).mp cover
  have unit := am_move w (am_one_left (x:=r)) am_refl am_refl (single r rq')
  exact ⟨(prime_iff_atom w hi).mpr (atom_associate w hi ((prime_iff_atom w hi).mp prime)
    ⟨e,unit_one w hi,unit⟩),single⟩

theorem string_mark (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (path : WeakString Q e o K L i d q T) :
    Gaussian Q e o i q ∧ ¬ SameRow Q q o := by
  have step : ∀ {q p b}, Gaussian Q e o i q → ¬ SameRow Q q o →
      CoverStep Q e (Gaussian Q e o i) q b → am_mul Q e o p q b →
      Gaussian Q e o i b ∧ ¬ SameRow Q b o := by
    intro q p b hq nq cover pq
    have hp := (weak_quotient w hi hq nq cover pq).1
    exact ⟨gaussian_mul w hi hp.1 hq pq,aq_live w pq hp.2.1 nq⟩
  exact path (fun q _ => Gaussian Q e o i q ∧ ¬ SameRow Q q o)
    (fun _ _ => step (unit_one w hi).1 (am_one_live w))
    (fun _ _ _ _ ih => step ih.1 ih.2)

theorem weak_start (cov : CoverStep Q e (Gaussian Q e o i) e b) (pe : am_mul Q e o p e b) :
    WeakString Q e o K L i d b (fun x y B => B = WeakEdge Q e o K L d p x y) :=
  fun _ begin' _ => begin' p b cov pe

theorem weak_append (path : WeakString Q e o K L i d q T)
    (cov : CoverStep Q e (Gaussian Q e o i) q b) (pq : am_mul Q e o p q b) :
    WeakString Q e o K L i d b (AppendEdge Q e o K L d p T) :=
  fun C begin' step => step q T p b (path C begin' step) cov pq

/-- There is a stationary realization for every starting position and
    boundary functional. Positivity of any step scale is not assumed. -/
theorem string_realize (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (dd : am_mul Q e o d d z) (path : WeakString Q e o K L i d q T)
    (ax : Aligned Q e x) (rh : Aligned Q e h) :
    ∃ y j B, Aligned Q e y ∧ Aligned Q e j ∧ T x y B ∧ BoundaryRead Q e o B h j := by
  suffices out : WeakString Q e o K L i d q T ∧
      ∃ y j B, Aligned Q e y ∧ Aligned Q e j ∧ T x y B ∧ BoundaryRead Q e o B h j from out.2
  refine path (fun q T => WeakString Q e o K L i d q T ∧
    ∃ y j B, Aligned Q e y ∧ Aligned Q e j ∧ T x y B ∧ BoundaryRead Q e o B h j) ?_ ?_
  · intro p b cov pe
    have hp := (weak_quotient w hi (unit_one w hi).1 (am_one_live w) cov pe).1
    obtain ⟨y,j,ay,rj,read⟩ := edge_realize w k' l' dd (ad_axis w pe) hp.2.1 ax rh
    exact ⟨weak_start cov pe,y,j,_,ay,rj,rfl,read⟩
  rintro a U p b ⟨path,u,k,F,ru,rk,trial,fst⟩ cov pa
  obtain ⟨ha,na⟩ := string_mark w hi path
  have hp := (weak_quotient w hi ha na cov pa).1
  obtain ⟨y,j,ay,rj,read⟩ := edge_realize w k' l' dd (ad_axis w pa) hp.2.1 ru rk
  exact ⟨weak_append path cov pa,y,j,_,ay,rj,⟨u,F,ru,trial,rfl⟩,boundary_glue w fst read⟩

#print axioms weak_quotient
#print axioms string_mark
#print axioms weak_start
#print axioms weak_append
#print axioms string_realize
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
