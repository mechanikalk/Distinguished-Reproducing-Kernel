import BLfHeadWindow
import BLfTailScale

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

/-- Contribution through cofactor l in the reading at p(l+z)+a,
    where s+(a+1)=p. This is p(T(l)+z P(l))−s P(l). -/
def BLfPart (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (p s l z v : X) : Prop :=
  ∃ x y h u r j, BOScan Q e o G o l x ∧ BOTotal Q e o G l y ∧
    am_mul Q e o z x h ∧ IntrinsicSum Q y h u ∧ am_mul Q e o p u r ∧
    am_mul Q e o s x j ∧ IntrinsicSum Q v j r

/-- The initial l cofactors satisfy the same full bound as the final l. -/
theorem blf_head (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (shift : BWnShift Q e o G) :
    ∀ k, rc_count Q e o k → ¬ SameRow Q k o →
      ∃ b, rc_count Q e o b ∧ ∀ p n q a z l d s N,
        rc_count Q e o p → rc_count Q e o n → CountDivision Q e o p n q a →
        rc_count Q e o z → rc_count Q e o l → Within Q e o b l → IntrinsicSum Q z l q →
        am_mul Q e o l l d → Within Q e o d q → rc_count Q e o s → Within Q e o s p →
        am_mul Q e o n n N →
        ∃ E K W, BLfPart Q e o G p s l z E ∧
          am_mul Q e o k E K ∧ am_mul Q e o p K W ∧ Box Q e o W N := by
  intro k hk nk
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨c,two⟩ := plus e e
  obtain ⟨g,hg,ck⟩ := cd_mul w (rc_succ (count_one w) two) hk
  obtain ⟨b,hb,late⟩ := blf_head_window w data shift g hg (aq_live w ck (ri_two_live w two) nk)
  refine ⟨b,hb,?_⟩
  intro p n q a z l d s N hp hn div hz hl bl zl ll dq hs sp nn
  have sums := bo_sum_data w data
  obtain ⟨x,left⟩ := bo_exists w data (rc_null am_refl) hl
  obtain ⟨y,base⟩ := bo_exists w sums (rc_null am_refl) hl
  obtain ⟨h,zx,_⟩ := am_total w (cd_axis w hz) x
  obtain ⟨u,yh⟩ := plus y h
  obtain ⟨r,pu,_⟩ := am_total w (cd_axis w hp) u
  obtain ⟨j,sx,_⟩ := am_total w (cd_axis w hs) x
  obtain ⟨E,jE⟩ := grp.reversible.onto j r
  obtain ⟨K,kE,_⟩ := am_total w (cd_axis w hk) E
  obtain ⟨W,pK,_⟩ := am_total w (cd_axis w hp) K
  have gap := an_swap w jE
  refine ⟨E,K,W,⟨x,y,h,u,r,j,left,base,zx,yh,pu,sx,gap⟩,kE,pK,?_⟩
  have hx := bo_signed w data left
  have hu := whole_add w (bo_signed w sums base) (whole_mul w (.inl hz) hx zx) yh
  have hE := bpo_diff w (whole_mul w (.inl hp) hu pu) (whole_mul w (.inl hs) hx sx) gap
  obtain ⟨i,gx,_⟩ := am_total w (cd_axis w hg) x
  obtain ⟨j₁,gu,_⟩ := am_total w (cd_axis w hg) u
  obtain ⟨Q₁,_,qq⟩ := cd_mul w div.1 div.1
  have bounds := late z l q d Q₁ x y h u i j₁ hz hl bl zl ll dq qq left base zx yh gx gu
  exact blf_tail_scale w two hk ck hp hn div hs sp hE qq pu sx gap gu gx bounds.2 bounds.1 kE pK nn

#print axioms BLfPart
#print axioms blf_head
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
