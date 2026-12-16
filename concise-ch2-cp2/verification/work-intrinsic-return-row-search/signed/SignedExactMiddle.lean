import SignedExactLocal
import SignedExactExchangeReturn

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

/-- An axial contact can be carried to the reference before
    constructing any outside point. Its repeated placement gives a
    middle point with the same column in both steps. -/
theorem hs_exact_local_middle (s : hs_exact_local Q e o) :
    let step (v x y : X) := ∃ H J, pmv_pair Q H J ∧ H x y ∧ J v e
    ∃ i v k, Q k e ∧ step v e i ∧ step v i k := by
  obtain ⟨_,off,access,_,_⟩ := hs_exact_local_base s
  obtain ⟨sym,zero,⟨x,y,xy,hit⟩,turn,root,_,G,g,oe⟩ := s
  have act {a : X} (ea : Aligned Q e a) (live : ¬ Origin Q a) :
      ∃ H J, sc_pair Q H J ∧ H e a := by
    obtain ⟨H,J,h,ha⟩ := (access ea).resolve_left
      (fun row => live (fun t at' => zero t ((row t).mpr at')))
    exact ⟨H,J,rw_motion_reflect sym access off h,ha⟩
  have loc : ∀ t, Q t e →
      ∃ a D, Bridge Q Q D ∧ D t a ∧ ∃ H J, sc_pair Q H J ∧ H e a := by
    intro t te
    obtain ⟨a,D,d,ta,ea⟩ := turn t te
    exact ⟨a,D,d,ta,act ea (fun h => (d.origin ta).mpr h e te)⟩
  have place : ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a := by
    obtain ⟨r,rx⟩ := g.2.1 x
    have fan := (g.2.2 oe oe rx).mp ((hs_col_pivot zero).mpr (hs_col_blank zero r))
    rcases hs_col_read.mp fan with ⟨_,ex,_⟩|⟨t,et,_,xt⟩
    · exact ⟨x,Eq,⟨fun u => ⟨u,rfl⟩,fun v => ⟨v,rfl⟩,
        by rintro _ _ _ _ rfl rfl; exact Iff.rfl⟩,rfl,ex⟩
    obtain ⟨a,D,d,ta,H,J,h,ea⟩ := loc t (sym _ _ et)
    obtain ⟨b,xb⟩ := d.left x
    obtain ⟨c,V,v,bc,ec⟩ := lc_touch sym loc h ea ((d.edge xb ta).mp xt)
    exact ⟨c,_,bridge_chain d v,⟨b,xb,bc⟩,ec⟩
  obtain ⟨a,V,d,xa,ea⟩ := place
  obtain ⟨_,_,p,ha⟩ := act ea (fun blank => (d.origin xa).mpr blank y hit)
  obtain ⟨b,ab,q⟩ := hs_ray_bridge d xa xy hit
  obtain ⟨k,ek,r⟩ := hs_ray_pair (rb_shift_back p) ha ab q
  have ke := sym _ _ r
  obtain ⟨H,J,i,h,ei,ik⟩ := (root k ek).resolve_left (fun blank => blank e ke)
  obtain ⟨v,ve⟩ := h.2.1.2.1 e
  exact ⟨i,v,k,ke,⟨H,J,h,ei,ve⟩,⟨H,J,h,ik,ve⟩⟩

/-- Under the shorter test, a solution at any mark suffices to
    recover the original reference and blank in the full test. -/
theorem hs_exact_local_restore (s : hs_exact_local Q e o) (sol : rax_solution Q i K L) :
    hs_exact_exchange Q e o := by
  obtain ⟨_,off,_,_,_⟩ := hs_exact_local_base s
  obtain ⟨_,zero,_,_,root,swap,_⟩ := s
  have live : ¬ Origin Q e := fun z => off (hs_col_blank z)
  have rows := rw_literal.mpr ⟨i,(rax_recover.mp sol).1⟩
  have scan := hs_exact_scan_build rows live (hs_exact_exchange_joint zero root swap).1 zero
  exact hs_exact_exchange_iff.mpr ⟨scan,live⟩

/-- The candidate mark is obtained unconditionally from the shorter
    test. Every such mark supports the pair exactly when the original
    reference admits an outside point. Any solution at any mark then
    suffices to force both unit scales and both cubic powers. -/
theorem hs_exact_local_selection (s : hs_exact_local Q e o) :
    let step (v x y : X) := ∃ H J, pmv_pair Q H J ∧ H x y ∧ J v e
    let middle (i : X) := ∃ v k, Q k e ∧ step v e i ∧ step v i k
    (∃ i, middle i) ∧ ∀ i, middle i →
      ((∃ K L, rax_solution Q i K L) ↔ ∃ x, ¬ Aligned Q e x) ∧
      (∀ a K L, rax_solution Q a K L →
        ∃ b c, IntrinsicSum Q i i b ∧ IntrinsicSum Q b i c ∧
          ∀ u v m n, Concise.ContactInput.observe Q i
            (hs_rescale Q i o u (rgc_eval Q i o m)) (hs_rescale Q i o v (rgc_partner Q i o n)) ↔
            u=i ∧ v=i ∧ m=c ∧ n=c) := by
  intro step middle
  refine ⟨hs_exact_local_middle s,?_⟩
  intro i path
  have frame (h : hs_exact_exchange Q e o) :
      DistinctAxis Q i ∧ ∃ j N D U, rw_marked Q i o j N D U := by
    obtain ⟨scan,live⟩ := hs_exact_exchange_forward h
    obtain ⟨_,_,all⟩ := (hs_exact_scan_split scan).resolve_right
      (fun collapse => live ((collapse e).symm ▸ s.2.1))
    obtain ⟨_,pin,j,N,D,U,w⟩ := all i path
    exact ⟨pin,j,N,_,U,ixc_restore w⟩
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ⟨K,L,sol⟩
    exact (hs_exact_local_iff.mp (hs_exact_local_restore s sol)).2
  · intro hit
    obtain ⟨_,j,N,D,U,w⟩ := frame (hs_exact_local_iff.mpr ⟨s,hit⟩)
    exact un_support.mp ⟨o,j,N,D,U,w⟩
  intro a K L sol
  obtain ⟨pin,j,N,D,U,w⟩ := frame (hs_exact_local_restore s sol)
  obtain ⟨b,ii⟩ := (an_group w).reversible.toProbeSum.total i i
  obtain ⟨c,bi⟩ := (an_group w).reversible.toProbeSum.total b i
  exact ⟨b,c,ii,bi,hs_exact_four_parameters w pin ii bi⟩

#print axioms hs_exact_local_middle
#print axioms hs_exact_local_restore
#print axioms hs_exact_local_selection
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
