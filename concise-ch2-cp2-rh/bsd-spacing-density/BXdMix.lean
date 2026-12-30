import BXdCount
import BXdPrice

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
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {E₀ : X → Prop}

/-- The indicator of the spacings dividing t. -/
def BXdDiv (Q : X → X → Prop) (e o t : X) : X → X → Prop :=
  BFsKeep Q o (fun i => CountDvd Q e o i t) (BAOnes Q e)

theorem bxd_div_data (w : rw_marked Q e o f M D P) (ht : rc_count Q e o t) :
    BOData Q e o (BXdDiv Q e o t) :=
  bxd_dvd_data w ht

/-- Charge a multiple of the quotient and one fixed amount at each
    retained spacing. Both contributions vanish at every miss. -/
def BXdMix (Q : X → X → Prop) (e o t b g i y : X) : Prop :=
  ∃ q z u v, BXdPrice Q e o t i q ∧ BXdDiv Q e o t i z ∧
    am_mul Q e o q b u ∧ am_mul Q e o z g v ∧ IntrinsicSum Q u v y

theorem bxd_mix (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (hb : rc_count Q e o b) (hg : rc_count Q e o g)
    (scan : BOScan Q e o (BXdPrice Q e o t) o n h)
    (cnt : BOScan Q e o (BXdDiv Q e o t) o n s)
    (hb' : am_mul Q e o h b x) (sg : am_mul Q e o s g y) (xy : IntrinsicSum Q x y z) :
    BOScan Q e o (BXdMix Q e o t b g) o n z := by
  have prices := bxd_data w ht
  have counts := bxd_div_data w ht
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  refine (scan (fun i u => Whole Q e o u ∧ ∀ s x y z,
    BOScan Q e o (BXdDiv Q e o t) o i s → am_mul Q e o u b x →
    am_mul Q e o s g y → IntrinsicSum Q x y z →
    BOScan Q e o (BXdMix Q e o t b g) o i z) ?_ ?_).2 s x y z cnt hb' sg xy
  · intro i u io uo
    refine ⟨.inl (rc_null uo),?_⟩
    intro s x y z read ub sg xy
    have xo := (am_zero w ub).mpr (.inl uo)
    have yo := (am_zero w sg).mpr (.inl (bk_empty w io read))
    exact bo_start io (am_trans (am_rev ((rc_add_zero w yo).mp xy)) xo)
  rintro i j u v hi ⟨hu,ih⟩ ij add
  have hj := rc_succ hi ij
  have nj := roc_live w hi ij
  have jo := cd_zero w hj (show SameRow Q o o from am_refl)
  obtain ⟨_,q,jq,uq⟩ := add.resolve_right (fun no => no.1 jo)
  have hq := prices.2.1 j q hj nj jq
  refine ⟨whole_add w hu hq uq,?_⟩
  intro s x y z read vb sg xy
  obtain ⟨l,old⟩ := bo_exists w counts (rc_null am_refl) hi
  obtain ⟨r,jr⟩ := counts.1 j hj nj
  have lr := bk_next w counts hi ij old jr read
  obtain ⟨a,ba,_⟩ := am_total w (cd_axis w hb) u
  obtain ⟨c,bc,_⟩ := am_total w (cd_axis w hb) q
  obtain ⟨d,gd,_⟩ := am_total w (cd_axis w hg) l
  obtain ⟨p,gp,_⟩ := am_total w (cd_axis w hg) r
  have ub := aq_comm w ba (am_star_axis w (whole_real w hu))
  have qb := aq_comm w bc (am_star_axis w (whole_real w hq))
  have lg := aq_comm w gd (am_star_axis w (whole_real w (bo_signed w counts old)))
  have rg := aq_comm w gp (am_star_axis w (whole_real w (counts.2.1 j r hj nj jr)))
  obtain ⟨m,ad⟩ := plus a d
  obtain ⟨k,cp⟩ := plus c p
  exact bo_next hi (ih l a d m old ub lg ad) ij (.inl ⟨jo,k,⟨q,r,c,p,jq,jr,qb,rg,cp⟩,
    bp_grid w (ad_right w grp uq ub qb vb) (ad_right w grp lr lg rg sg) xy ad cp⟩)

#print axioms BXdDiv
#print axioms bxd_div_data
#print axioms BXdMix
#print axioms bxd_mix
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
