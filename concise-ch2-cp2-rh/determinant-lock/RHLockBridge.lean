import RHLockUnique
import RHLockRange
import RHLockObstruction

set_option autoImplicit false
set_option genInjectivity false

noncomputable section
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Lock

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open TracePivot

variable {X : Type} {Q M D P : X → X → Prop} {e o f : X}
variable {w : rw_marked Q e o f M D P}

local infix:50 " ≐ " => TracePivot.eqv
local infixl:65 " +ᵣ " => TracePivot.add
local infixl:70 " *ᵣ " => TracePivot.mul

theorem axis_parameter (x : Scalar w)
    (H : TripleIndex → TripleIndex → Scalar w) (G : PairIndex → PairIndex → Scalar w) :
    (∃ A B, fibre (recovered w) H G A B x) ↔ ∀ z, x.name z → MuSix Q e o z := by
  apply (kernel_parameters (recovered w) H G).trans
  constructor
  · exact fun h _ hz => (root_iff hz).mp h
  intro h
  obtain ⟨z,hz⟩ := x.total
  exact (root_iff hz).mpr (h z hz)

theorem four_parameter (i : Four)
    (H : TripleIndex → TripleIndex → Four) (G : PairIndex → PairIndex → Four) :
    (∃ A B, fibre four H G A B i) ↔ i ≠ .z :=
  (kernel_parameters four H G).trans (four_root i)

/-- On the recovered axis squaring maps the kernel parameters
    onto all cube roots. The fourth power of a cube root is itself. -/
theorem parameter_square (x : Scalar w) :
    (∃ z, root (recovered w) z ∧ square (recovered w) z ≐ x) ↔
    cube (recovered w) x ≐ unit w := by
  constructor
  · rintro ⟨z,h,t⟩
    exact chain (rev (cube_congr (recovered w) t))
      (chain (cube_square (recovered w) z) h.2)
  intro c
  let y := square (recovered w) x
  have sq : square (recovered w) y ≐ x :=
    chain (ma x x y) (chain (mc (refl x) c) (TracePivot.um _))
  have eq : sixth (recovered w) y ≐ unit w :=
    chain (rev (cube_square (recovered w) y)) (chain (cube_congr (recovered w) sq) c)
  obtain ⟨z,hz⟩ := y.total
  exact ⟨y,(root_iff hz).mpr ((sixth_iff hz).mp eq),sq⟩

theorem finite_phase_iff {F : Four → Scalar w} (h : encodes F) (i : Four) :
    i ≠ .z ↔ cube (recovered w) (F i) ≐ unit w := by
  obtain ⟨z,_,inj,cover,_⟩ := h
  constructor
  · intro ne
    rcases (cover (F i)).mpr ⟨i,refl _⟩ with zero|c
    · exact (ne ((inj i Four.z).mp (chain zero (rev z)))).elim
    exact c
  intro c same
  cases same
  have eq := chain (rev c) (chain (mc z (refl _)) (mz _))
  exact am_one_live w (eq _ _ (unit_rep w) (zero_rep w))

/-- For all four choices of Gram matrices and either labelling of the
    finite field, the finite kernel phases are exactly the squares of
    the phases in the original determinant kernel. -/
theorem kernel_bridge {F : Four → Scalar w} (h : encodes F) (i : Four)
    (H : TripleIndex → TripleIndex → Four) (G : PairIndex → PairIndex → Four)
    (J : TripleIndex → TripleIndex → Scalar w) (L : PairIndex → PairIndex → Scalar w) :
    (∃ A B, fibre four H G A B i) ↔
      ∃ z U V, fibre (recovered w) J L U V z ∧ square (recovered w) z ≐ F i := by
  apply ((four_parameter i H G).trans (finite_phase_iff h i)).trans
  apply (parameter_square (F i)).symm.trans
  constructor
  · rintro ⟨z,t,p⟩
    obtain ⟨U,V,q⟩ := (kernel_parameters (recovered w) J L).mpr t
    exact ⟨z,U,V,q,p⟩
  rintro ⟨z,U,V,q,p⟩
  exact ⟨z,(kernel_parameters (recovered w) J L).mp ⟨U,V,q⟩,p⟩

theorem same_square (x y : Scalar w) :
    (x *ᵣ x ≐ y *ᵣ y) ↔ (y ≐ x) ∨ (x +ᵣ y ≐ zero w) := by
  have eq : (x +ᵣ y) *ᵣ x ≐ (x *ᵣ y) +ᵣ (x *ᵣ x) :=
    chain (add_mul _ _ _) (chain (acomm _ _) (ac (mcomm _ _) (refl _)))
  constructor
  · intro h
    rcases split_zero (x +ᵣ y) with z|nz
    · exact .inr z
    exact .inl (rev (mul_cancel nz (chain eq
      (chain (ac (refl _) h) (rev (add_mul x y y))))))
  rintro (h|z)
  · exact rev (mc h h)
  have null (a : Scalar w) := chain (mc z (refl a)) (mz a)
  exact add_cancel (chain (rev eq) (chain (null x) (chain (rev (null y)) (add_mul _ _ _))))

/-- The two signs are distinct on the original axis. Each nonzero finite
    parameter has precisely these two original kernel parameters above it. -/
theorem two_lifts {F : Four → Scalar w} (h : encodes F) (i : Four) (live : i ≠ .z)
    (H : TripleIndex → TripleIndex → Scalar w) (G : PairIndex → PairIndex → Scalar w) :
    ∃ a b : Scalar w, (¬ a ≐ b) ∧ (a +ᵣ b ≐ zero w) ∧
      ∀ t, ((∃ U V, fibre (recovered w) H G U V t) ∧ (t *ᵣ t ≐ F i)) ↔ (t ≐ a) ∨ (t ≐ b) := by
  have third := (finite_phase_iff h i).mp live
  obtain ⟨a,root_a,sq⟩ := (parameter_square (F i)).mpr third
  let b := TracePivot.sub (zero w) a
  have sum : a +ᵣ b ≐ zero w := restore _ _
  have one : ¬ unit w ≐ zero w := fun h => am_one_live w (h _ _ (unit_rep w) (zero_rep w))
  have live_a : ¬ a ≐ zero w := fun z =>
    one (chain (rev root_a.1) (chain (mc z (refl (conjugate a))) (mz _)))
  have two : ¬ unit w +ᵣ unit w ≐ zero w :=
    fun z => TraceClosure.numeral_nonzero w 1 (chain (ac (az _) (refl _)) z)
  have ne : ¬ a ≐ b := by
    intro eq
    exact TracePivot.nonzero two live_a (chain (add_mul _ _ _)
      (chain (ac (mu a) (chain (mu a) eq)) sum))
  refine ⟨a,b,ne,sum,?_⟩
  intro t
  constructor
  · rintro ⟨_,p⟩
    rcases (same_square a t).mp (chain sq (rev p)) with eq|z
    · exact .inl eq
    exact .inr (add_cancel (chain z (rev sum)))
  intro e
  have t2 : t *ᵣ t ≐ F i := by
    apply chain _ sq
    apply rev
    apply (same_square a t).mpr
    rcases e with eq|eq
    · exact .inl eq
    exact .inr (chain (ac (refl a) eq) sum)
  have six := chain (rev (cube_square (recovered w) t))
    (chain (cube_congr (recovered w) t2) third)
  obtain ⟨z,hz⟩ := t.total
  exact ⟨(kernel_parameters (recovered w) H G).mpr
    ((root_iff hz).mpr ((sixth_iff hz).mp six)),t2⟩

#print axioms axis_parameter
#print axioms four_parameter
#print axioms parameter_square
#print axioms finite_phase_iff
#print axioms kernel_bridge
#print axioms same_square
#print axioms two_lifts
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Lock
