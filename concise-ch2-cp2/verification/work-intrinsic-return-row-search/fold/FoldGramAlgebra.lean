import FoldHistory
import SignedTrace
import SignedInterior
import SignedMatrix
import SignedPacket
import SignedCycles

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

open NativeIncidencePlane (Times)
open PencilMoves (zero_axis product_axis)
open Fibres ContactsTest Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open EdgeTest Positive ScriptSign ReversalAxis

variable {sign : Bool} {A₀ A₁ A₂ : X × X}
variable {a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ x' y' z' : X}

/-- A cyclic change of parentheses in a scalar triple. -/
theorem hs_tri_turn (w : rw_marked Q e o f M D P)
    (rc : Aligned Q e c) (ab : am_mul Q e o a b p)
    (bc : am_mul Q e o b c q) (pc : am_mul Q e o p c t) :
    am_mul Q e o q a t :=
  am_compose w (aq_comm w bc rc) (aq_comm w ab (ad_axis w bc)) (aq_comm w pc rc)

/-- One signed cofactor contribution. The negative product plus
    that contribution gives the positive product. -/
theorem hs_tri_term (w : rw_marked Q e o f M D P)
    (xy : am_mul Q e o x y i) (ab : am_mul Q e o a b j)
    (si : am_mul Q e o s i p) (sj : am_mul Q e o s j n) :
    ∃ r h, hp_minor Q e o x a b y r ∧ am_mul Q e o s r h ∧ IntrinsicSum Q n h p := by
  obtain ⟨r,sum⟩ := (an_group w).reversible.onto j i
  obtain ⟨h,sr,_⟩ := am_total w (ad_axis w si) r
  exact ⟨r,h,⟨i,j,xy,ab,sum⟩,sr,ag_distrib w sum sj sr si⟩

/-- Use the project's actual pair reading. Its spread times the full
    diagonal product is the corresponding negative determinant term. -/
theorem hs_tri_edge (w : rw_marked Q e o f M D P)
    (aa : hs_form Q e o sign A₀ A₀ a) (bb : hs_form Q e o sign A₁ A₁ b)
    (ab : hs_form Q e o sign A₀ A₁ x) (ba : hs_form Q e o sign A₁ A₀ x')
    (rc : Aligned Q e c) (ij : am_mul Q e o a b i) (pair : am_mul Q e o x x' j)
    (diag : am_mul Q e o i c d) (neg : am_mul Q e o j c n) (ni : ¬ SameRow Q i o) :
    ∃ q t, hs_read Q e o sign A₀.1 A₀.2 A₁.1 A₁.2 q t ∧ am_mul Q e o d t n := by
  have ri := ad_axis w diag
  obtain ⟨t,frac,_⟩ := hs_div_total w (ad_axis w neg) ri
  obtain ⟨q,qt⟩ := (an_group w).reversible.onto t e
  have it := aq_comm w ((hs_div_exact w ri ni).mp frac) ri
  exact ⟨q,t,⟨a,b,x,x',i,j,aa,bb,ab,ba,ij,pair,ni,frac,an_swap w qt⟩,
    am_compose w (aq_comm w diag rc) it (aq_comm w neg rc)⟩

/-- Cancel the common live denominator in an additive relation. -/
theorem hs_tri_cancel (w : rw_marked Q e o f M D P) (nd : ¬ SameRow Q d o)
    (dx : am_mul Q e o d x a) (dy : am_mul Q e o d y b)
    (dz : am_mul Q e o d z c) (sum : IntrinsicSum Q a b c) :
    IntrinsicSum Q x y z := by
  obtain ⟨u,xu⟩ := (an_group w).reversible.toProbeSum.total x y
  obtain ⟨v,du,_⟩ := am_total w (ad_axis w dx) u
  have vc := (an_group w).single (ag_distrib w xu dx dy du) sum
  exact (ag_rows w am_refl am_refl ((am_cancel w nd du dz).mpr vc)).mp xu

/-- The real part is the unique row whose double is the trace.
    The half used here is constructed in the same geometry. -/
theorem hs_tri_real (w : rw_marked Q e o f M D P) (h : hs_trace Q e o a t) :
    ∃ r, am_star Q e o r r ∧ IntrinsicSum Q r r t ∧
      ∀ u, Aligned Q e u → IntrinsicSum Q u u t → SameRow Q r u := by
  obtain ⟨b,bb,sb,_⟩ := hs_interior_half w
  have st := (hs_trace_axis w h).2
  have rt := am_star_axis w st
  obtain ⟨r,tr,_⟩ := am_total w rt b
  refine ⟨r,ac_star_product w st sb tr tr,ag_distrib w bb tr tr (am_one_right w rt),?_⟩
  intro u ru uu
  obtain ⟨v,bv,_⟩ := am_total w (am_star_axis w sb) u
  have twice := ag_distrib w bb (aq_comm w bv ru) (aq_comm w bv ru) (am_one_right w ru)
  have both := ag_distrib w uu bv bv (aq_comm w tr (am_star_axis w sb))
  exact (an_group w).single both twice

#print axioms hs_tri_turn
#print axioms hs_tri_term
#print axioms hs_tri_edge
#print axioms hs_tri_cancel
#print axioms hs_tri_real
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
