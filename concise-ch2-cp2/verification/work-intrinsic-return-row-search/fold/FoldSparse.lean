import FoldTwice
import SignedExactTableDirection

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

open Release

/-- A single reconstructed output at a single column distinguishes
    the blank from the reference. Only these two readings are used. The placement test is needed at most at f itself. -/
theorem hs_echo_sparse (zero : Origin (Links K) o)
    (place : Aligned (Links K) e f → Origin (Links K) f ∨
      ∃ H J, pmv_pair (Links K) H J ∧ H e f)
    (yes : SaturatedRead K e f (JointRead K e f o) o t z)
    (no : ¬ SaturatedRead K e f (JointRead K e f o) e t z) :
    ¬ Aligned (Links K) e f ∧ sx_quiet (Links K) f e := by
  obtain ⟨a,b,oa,tb,j⟩ := yes
  have same : Same (Links K) f o e := by
    obtain ⟨_,_,_,_,_,⟨_,_,_,slide,oe,_⟩,_⟩ := j
    exact slide.along oe
  refine ⟨?_,fun w fw h => zero w ((same w fw).mpr h)⟩
  intro ef
  have also : Same (Links K) e o e := by
    intro w ew
    apply total_on_line same
    rcases place ef with blank|⟨_,_,m,mf⟩
    · exact hs_col_blank blank w
    exact total_aligned_flip ((m.1.2.2 mf w).mp (total_aligned_flip (rw_align ew)))
  have v : Variation K e f o e := .inr ⟨also,same⟩
  exact no ⟨a,b,chain_at_prepend v.symm oa,tb,j⟩

/-- The two observations are forced on a returning table. The
    singleton record at e already forces the diagonal to change. -/
theorem hs_echo_contrast (r : ReturnsAt K e f o) :
    let A := SaturatedRead K e f (JointRead K e f o)
    A o e e ∧ ¬ A e e e := by
  intro A
  refine ⟨(r.2 o e e).mp (r.1.1 e),?_⟩
  intro test
  have ee := (r.2 e e e).mpr test
  obtain ⟨_,_,x,y,sx,seen,away⟩ := hs_strict_stage r (Release.single e) ⟨e,rfl⟩
  change x=e at sx
  subst x
  have eq := datum_functional r.datum e e y e seen.2.2.2 ee
  subst y
  exact away e rfl am_refl

/-- Apply the two-cell test at the actual reference of a return.
    Its axis orbit supplies the required single placement. -/
theorem hs_echo_direction (r : ReturnsAt K e f o) :
    ¬ Aligned (Links K) e f ∧ sx_quiet (Links K) f e := by
  obtain ⟨yes,no⟩ := hs_echo_contrast r
  refine hs_echo_sparse r.1.2.1 ?_ yes no
  intro ef
  rcases r.1.2.2.1.1 f ef with eq|⟨H,J,h,step⟩
  · exact .inl (eq.symm ▸ r.1.2.1)
  exact .inr ⟨H,J,⟨h.1,h.2.1,fun a b => (h.link a b).mp⟩,step⟩

/-- One positive and one negative reconstructed reading supply the
    missing direction and the aligned contact together. No full return,
    prescribed answer formula or growth law is used. -/
theorem hs_echo_recovery (zero : Origin (Links K) o)
    (turn : ∀ x, Links K x e → ∃ a V, Bridge (Links K) (Links K) V ∧
      V x a ∧ Aligned (Links K) e a)
    (root : ∀ a, Aligned (Links K) e a → Origin (Links K) a ∨
      ∃ H J u, pmv_pair (Links K) H J ∧ H e u ∧ H u a)
    (law : ∀ H J A B, pmv_pair (Links K) H J → pmv_pair (Links K) A B → ∀ x y z, (x=e ∨ x=o) →
      Chain (Chain H A) (Chain H A) x y → Chain (Chain H H) (Chain A A) x z → y=z)
    (move : ∃ G, hs_col_action (Links K) G ∧ G o e)
    (yes : SaturatedRead K e f (JointRead K e f o) o t z)
    (no : ¬ SaturatedRead K e f (JointRead K e f o) e t z) :
    hs_exact_exchange (Links K) e o := by
  have place : Aligned (Links K) e f → Origin (Links K) f ∨
      ∃ H J, pmv_pair (Links K) H J ∧ H e f := by
    intro ef
    rcases root f ef with blank|⟨_,_,u,h,eu,uf⟩
    · exact .inl blank
    exact .inr ⟨_,_,pmv_join h h,u,eu,uf⟩
  obtain ⟨off,quiet⟩ := hs_echo_sparse zero place yes no
  have sym : ∀ x y, Links K x y → Links K y x := fun _ _ => links_swap
  exact hs_exact_quiet_iff.mpr ⟨sym,zero,⟨f,off,quiet⟩,turn,root,
    hs_twice_order sym zero root off law,move⟩

#print axioms hs_echo_sparse
#print axioms hs_echo_contrast
#print axioms hs_echo_direction
#print axioms hs_echo_recovery
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
