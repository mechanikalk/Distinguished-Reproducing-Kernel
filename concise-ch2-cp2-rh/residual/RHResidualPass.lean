import RHResidualLine
import RHResidualEdge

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

/-- Carry both the second column and the action on an arbitrary starting
    column. The first step has position and flux equal to the unit as
    rows. No substitution of equal names is needed. -/
theorem residual_columns (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (rz : Aligned Q e z) (path : Columns Q e o S K L z x u h v g) :
    Aligned Q e v ∧ Aligned Q e g ∧
    ((u=e ∧ v=o ∧ g=e) ∨ Energy Q e o z v g) ∧
    ∀ a b c, Aligned Q e a → Aligned Q e b → IntrinsicSum Q a b c →
      Energy Q e o z a c → ∃ r s, Combination Q e o a b u v r ∧
      Combination Q e o a b h g s ∧ Energy Q e o z r s := by
  refine path (fun _ u h v g => Aligned Q e v ∧ Aligned Q e g ∧
    ((u=e ∧ v=o ∧ g=e) ∨ Energy Q e o z v g) ∧
    ∀ a b c, Aligned Q e a → Aligned Q e b → IntrinsicSum Q a b c →
      Energy Q e o z a c → ∃ r s, Combination Q e o a b u v r ∧
      Combination Q e o a b h g s ∧ Energy Q e o z r s) ?_ ?_
  · refine ⟨am_null w,am_unit,.inl ⟨rfl,rfl,rfl⟩,?_⟩
    intro a b c ra rb sum bal
    obtain ⟨one,two⟩ := combine_start w ra rb sum
    exact ⟨a,c,one,two,bal⟩
  rintro _ u _ v g _ _ x j y k ⟨rv,rg,base,ind⟩ edge one two
  have pos := (residual_edge w hi eq k' l' edge).1
  obtain ⟨ry,rk⟩ := norm_step_axes w rv rg two
  refine ⟨ry,rk,.inr ?_,?_⟩
  · rcases base with ⟨_,vo,ge⟩|bal
    · subst v g
      obtain ⟨_,_,zo,ek,no,ny⟩ := two
      have ke := am_rev ((rc_add_zero w ((am_zero w zo).mpr (.inr am_refl))).mp ek)
      have ye := am_trans (am_rev ((rc_add_zero w ((am_zero w no).mpr (.inr am_refl))).mp
        (an_swap w ny))) ke
      have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w) e
      exact ⟨o,e,o,e,ro_zero,ro_unit w,am_zero_right w rz,zero.2,
        ap_compat w (ap_scalar w am_unit) (am_rev ke) (am_rev ye) am_refl⟩
    exact norm_energy w rz pos two bal
  intro a b c ra rb sum init
  obtain ⟨r,s,cu,ch,bal⟩ := ind a b c ra rb sum init
  obtain ⟨p,cy⟩ := combine_total w ra rb x y
  obtain ⟨q,cj⟩ := combine_total w ra rb j k
  exact ⟨p,q,cy,cj,norm_energy w rz pos (combine_step w one two cu ch cy cj) bal⟩

/-- At arbitrary trace t the second pass has position t v. The alternatives
    distinguish the initial columns from a traversal with positive work. -/
theorem residual_pass (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (rz : Aligned Q e z) (path : PathTrace Q e o S K L z x t) :
    IntrinsicSum Q e e t ∨
      ∃ u h v g b r s, Columns Q e o S K L z x u h v g ∧
        Diagonal Q u v g t ∧ Energy Q e o z v g ∧
        IntrinsicSum Q v b g ∧ Combination Q e o v b u v r ∧
        Combination Q e o v b h g s ∧ am_mul Q e o v t r ∧ Energy Q e o z r s := by
  obtain ⟨u,h,v,g,col,d,dg,td⟩ := path
  obtain ⟨rv,rg,base,again⟩ := residual_columns w hi eq k' l' rz col
  have group := an_group w
  rcases base with ⟨rfl,rfl,rfl⟩|bal
  · exact .inl (ro_back w td dg)
  obtain ⟨b,db,_⟩ := group.inverse d
  have vb := ro_back w (an_swap w dg) db
  have ub := ro_back w td db
  obtain ⟨r,s,cu,ch,bal'⟩ := again v b g rv (az_diff_axis w rv rg vb) vb bal
  obtain ⟨_,_,vu,bv,first⟩ := id cu
  obtain ⟨_,vt,_⟩ := am_total w rv t
  have same := group.single (ag_distrib w ub vu (aq_comm w bv rv) vt) first
  exact .inr ⟨u,h,v,g,b,r,s,col,⟨d,dg,td⟩,bal,vb,cu,ch,
    am_move w vt am_refl am_refl same,bal'⟩

/-- A finite trace zero is nonreal and critical, with no DistinctAxis. -/
theorem residual_trace (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (cs : Casimir Q e o s c) (shift : IntrinsicSum Q c e z)
    (path : PathTrace Q e o S K L z x t) (zero : SameRow Q t o) :
    Aligned Q e s ∧ (¬ am_star Q e o s s) ∧ Critical Q e o s := by
  obtain ⟨a,_,_,_,split,prod,neg,twice,four⟩ := id cs
  obtain ⟨d,td⟩ := (an_group w).reversible.onto a s
  have dd := shift_square w split prod neg twice four shift td
  rcases residual_pass w hi eq k' l' (am_closed w dd (ad_axis w dd)) path with two|pass
  · exact (ri_two_live w two zero).elim
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,vt,bal⟩ := pass
  exact residual_zero w cs shift bal ((am_zero w vt).mpr (.inr zero))

#print axioms residual_columns
#print axioms residual_pass
#print axioms residual_trace
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
