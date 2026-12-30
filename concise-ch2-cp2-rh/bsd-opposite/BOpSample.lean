import BOpCover
import BOpBetween
import BOpPrice
import BOpChord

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

/-- The test at one magnification is forced by the test on just
    one residue class at a larger magnification. The larger scale
    is fixed before the residue or modulus is known. -/
theorem bop_sample (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hk : rc_count Q e o k) (linear : BGrLinear Q e o k G)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) :
    ∃ l, rc_count Q e o l ∧ ¬ SameRow Q l o ∧
    ∀ a u, rc_count Q e o a → rc_count Q e o u → ¬ SameRow Q u o →
    (∃ b, rc_count Q e o b ∧
      ∀ x v y s, rc_count Q e o x → ¬ SameRow Q x o → Within Q e o b x →
        CongruentCount Q e o u x a → BOTotal Q e o G x v →
        am_mul Q e o l v y → am_mul Q e o x x s → Box Q e o y s) →
    ∃ c, rc_count Q e o c ∧ ∀ n y x s, rc_count Q e o n → ¬ SameRow Q n o →
        Within Q e o c n → BOTotal Q e o G n y →
        am_mul Q e o m y x → am_mul Q e o n n s → Box Q e o x s := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨p,hp,np,price⟩ := bop_price w
  obtain ⟨l,hl,pm⟩ := cd_mul w hp hm
  refine ⟨l,hl,aq_live w pm np nm,?_⟩
  rintro a u ha hu nu ⟨b,hb,check⟩
  obtain ⟨k₁,hk₁,ku⟩ := cd_mul w hk hu
  obtain ⟨k₂,hk₂,k₁u⟩ := cd_mul w hk₁ hu
  obtain ⟨k₃,hk₃,lk₂⟩ := cd_mul w hl hk₂
  obtain ⟨b₁,bb⟩ := plus b k₃
  obtain ⟨c,hc,cover⟩ := bop_cover w ha hu nu (count_add w hb hk₃ bb)
  refine ⟨c,hc,?_⟩
  intro n y x s hn _ cn total my ns
  obtain ⟨z,j,i,hz,nz,bz',za,hj,ju,zj,zu,ia,uz⟩ := cover n hn cn
  have bz := within_trans w ⟨k₃,hk₃,bb⟩ bz'
  have zi : Within Q e o z i := ⟨u,hu,zu⟩
  have zn : Within Q e o z n := ⟨j,hj,zj⟩
  have hi := count_add w hz hu zu
  have ni : ¬ SameRow Q i o := fun io => nz (ro_proper w (roc_nonnegative w hz)
    (roc_nonnegative w hu) ((ag_rows w am_refl am_refl io).mp zu)).1
  obtain ⟨r,hr,ir⟩ := cd_mul w hi hi
  obtain ⟨t,_,ps⟩ := cd_mul w hp (count_mul w hn hn ns)
  obtain ⟨e₁,nn⟩ := plus n n
  have span := bds_harmonic_add w zn (within_trans w uz zn) zu nn
  obtain ⟨r₁,r₂,r₃,rr,r12,r23,r3t⟩ := price n i r s t hn hi ⟨e₁,nn,span⟩ ir ns ps
  obtain ⟨a₁,slope⟩ := bo_exists w data (rc_null am_refl) hz
  obtain ⟨v,left⟩ := bo_exists w (bo_sum_data w data) (rc_null am_refl) hz
  obtain ⟨g,right⟩ := bo_exists w (bo_sum_data w data) (rc_null am_refl) hi
  obtain ⟨z₁,_,zz⟩ := cd_mul w hz hz
  have rl := cd_axis w hl
  obtain ⟨v₁,lv,_⟩ := am_total w rl v
  obtain ⟨g₁,lg,_⟩ := am_total w rl g
  have lbox := be_extent w (be_both w hz hi zi zz ir) (check z v v₁ z₁ hz nz bz za left lv zz)
  have rbox := check i g g₁ r hi ni (within_trans w bz zi) ia right lg ir
  obtain ⟨b₂,hb₂,ki⟩ := cd_mul w hk hi
  obtain ⟨d,hd,bu⟩ := cd_mul w hb₂ hu
  obtain ⟨h,hh,du⟩ := cd_mul w hd hu
  obtain ⟨h₁,_,lh⟩ := cd_mul w hl hh
  have ik₁ := packet_commute w (aq_comm w ku (cd_axis w hu)) (aq_comm w ki (cd_axis w hi))
    (aq_comm w bu (cd_axis w hu))
  have ik₂ := packet_commute w (aq_comm w k₁u (cd_axis w hu)) ik₁ (aq_comm w du (cd_axis w hu))
  have ik₃ := packet_commute w lk₂ ik₂ lh
  have h₁r := be_mono w hi
    (within_trans w ⟨b,hb,an_swap w bb⟩ (within_trans w bz' zi)) ik₃ ir
  have shrink : ∀ v x, Box Q e o v h → am_mul Q e o l v x → Box Q e o x r :=
    fun _ _ box lx => be_extent w h₁r (bq_box_mul w (be_self w hl) box lx lh)
  obtain ⟨j₁,ja,_⟩ := am_total w (cd_axis w hj) a₁
  obtain ⟨u₁,ua,_⟩ := am_total w (cd_axis w hu) a₁
  obtain ⟨x₁,vj⟩ := plus v j₁
  obtain ⟨x₂,vu⟩ := plus v u₁
  obtain ⟨v₂,err⟩ := grp.reversible.onto x₁ y
  obtain ⟨v₃,last⟩ := grp.reversible.onto x₂ g
  obtain ⟨y₂,lv₂,_⟩ := am_total w rl v₂
  obtain ⟨y₃,lv₃,_⟩ := am_total w rl v₃
  have small := shrink _ _ (bop_chord w data hk linear hu hz nz zu ki bu du hj ju zj
    slope left total ja vj err) lv₂
  have end' := shrink _ _ (bop_chord w data hk linear hu hz nz zu ki bu du hu (bo_inside w) zu
    slope left right ua vu last) lv₃
  obtain ⟨X₁,px,_⟩ := am_total w (cd_axis w hp) x
  exact be_drop w hp np (count_mul w hn hn ns)
    (whole_mul w (.inl hm) (bo_signed w (bo_sum_data w data) total) my) px ps
    (be_extent w r3t (bop_between w hl hj ju hr ja ua vj err vu last lv lv₂ lg lv₃
      (am_compose w pm my px) lbox small rbox end' rr r12 r23 (bo_signed w data slope)))

#print axioms bop_sample
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
