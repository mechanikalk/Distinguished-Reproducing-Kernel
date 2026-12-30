import BExMass
import BExCost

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

/-- Moving to a larger clearing preserves the signed imbalance.
    Two steps after the cut the reciprocal prefix is exactly twice
    the cleared mass. The bound therefore holds at every late index. -/
theorem bex_cut (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (out : BOData Q e o H)
    (hr : rc_count Q e o r) (cut : BRvCut Q e o G r H)
    (hl : rc_count Q e o l) (nl : ¬ SameRow Q l o)
    (mass : BOScan Q e o (BCnPart Q e o G l) o r v)
    (hj : Whole Q e o j) (jv : am_mul Q e o j v x)
    (two : IntrinsicSum Q e e p) (four : IntrinsicSum Q p p a)
    (fl : am_mul Q e o a l y) (xy : IntrinsicSum Q x y z) (low : Within Q e o z o) :
    ∃ B, rc_count Q e o B ∧
      ∀ n v x s d q, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o B n →
        BOTotal Q e o (BODiv Q e o H) n v → am_mul Q e o j v x →
        am_mul Q e o n n s → IntrinsicSum Q s s d → IntrinsicSum Q x d q →
        Smaller Q e o q o := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨b,eight⟩ := plus a a
  obtain ⟨t,rt⟩ := plus r e
  obtain ⟨c,tc⟩ := plus t e
  have ha := count_add w (rc_succ (count_one w) two) (rc_succ (count_one w) two) four
  refine bex_head w out hj (rc_succ (rc_succ hr rt) tc) two four eight ?_
  intro d m s Y Z hd _ cd hm _ _ cover read js bm u YZ
  have td := bh_up w ⟨e,count_one w,am_one_live w,tc⟩ cd
  have rd := within_trans w ⟨e,count_one w,rt⟩ (within_trans w ⟨e,count_one w,tc⟩ cd)
  obtain ⟨v',mass'⟩ := bcn_mass_read w data hr (l := m)
    (fun i q k o' h hi ni ir => cover i q k o' h hi ni (within_trans w ir rd))
  have vv := brv_prefix w data out hr cut hd ⟨t,rt,td⟩ hm cover mass' read
  obtain ⟨X,jv',_⟩ := am_total w (am_star_axis w (whole_real w hj)) v'
  obtain ⟨A,_,fm⟩ := cd_mul w ha hm
  obtain ⟨T,XA⟩ := plus X A
  have small := bex_mass_low w data hl nl hm mass mass' hj jv jv' ha fl fm xy XA low
  have TT := bp_grid w (ag_distrib w vv jv' jv' js) (ad_right w grp eight fm fm bm) YZ XA XA
  exact bds_harmonic_add w small small TT (grp.reversible.toProbeSum.zero (ra_origin w) o).1

#print axioms bex_cut
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
