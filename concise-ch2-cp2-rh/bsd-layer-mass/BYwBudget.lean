import BYwBudget3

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

theorem byw_budget_zero (w : rw_marked Q e o f M D P)
    (rule : BYwRule Q e o F a b J n) (hJ : rc_count Q e o J)
    (Jk : IntrinsicSum Q J e k) (kk : am_mul Q e o k k l)
    (lim : Within Q e o i n) (il : Smaller Q e o i l)
    (scan : BOScan Q e o F o i s) : SameRow Q s o := by
  have hl := count_mul w (rc_succ hJ Jk) (rc_succ hJ Jk) kk
  refine scan (fun p u => Within Q e o p i → SameRow Q u o)
    (fun _ _ _ uo _ => uo) ?_ (bo_inside w)
  intro d p u v hd prev dp step pi
  have hp := rc_succ hd dp
  have np := roc_live w hd dp
  have pl := (bds_bound w (.inl hl) hp).resolve_right
    (fun back => read_no_back w il (within_trans w back pi))
  obtain ⟨_,z,pz,uz⟩ := step.resolve_right (fun miss => miss.1 (cd_zero w hp am_refl))
  obtain ⟨j,root⟩ := bwn_root w hp
  obtain ⟨m,jj,mp⟩ := root.2.1
  have zo := (rule p j z hp np (within_trans w pi lim) root pz).1
    (byw_budget_below w hJ Jk kk pl root.1 jj mp)
  exact am_trans (am_rev ((rc_add_zero w zo).mp uz))
    (prev (within_trans w ⟨e,count_one w,dp⟩ pi))

/-- The bound holds on every prefix before the next square.
    Advancing the root consumes only the new part of that prefix. -/
theorem byw_budget_prefix (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F)
    (pos : ∀ p z, rc_count Q e o p → ¬ SameRow Q p o → F p z → rc_count Q e o z)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) (hJ : rc_count Q e o J)
    (two : IntrinsicSum Q e e q) (three : IntrinsicSum Q q e t)
    (ta : am_mul Q e o t a A) (tb : am_mul Q e o t b B) (JB : am_mul Q e o J B c)
    (rule : BYwRule Q e o F a b J n) (Jr : Within Q e o J r) :
    ∀ g h i s, IntrinsicSum Q r e g → am_mul Q e o g g h →
      rc_count Q e o i → Within Q e o i n → Smaller Q e o i h →
      BOScan Q e o F o i s → BYwBudgetSlack Q e o J A c r s := by
  have ht := rc_succ (rc_succ (count_one w) two) three
  have hA := count_mul w ht ha ta
  have hB := count_mul w ht hb tb
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨d,hd,Jd⟩ := Jr
  refine rc_induct hd (fun l => ∀ r, IntrinsicSum Q J l r →
    ∀ g h i s, IntrinsicSum Q r e g → am_mul Q e o g g h →
      rc_count Q e o i → Within Q e o i n → Smaller Q e o i h →
      BOScan Q e o F o i s → BYwBudgetSlack Q e o J A c r s) ?_ ?_ r Jd
  · intro l lo j Jl g h i s jg gg _ lim ih scan
    have Jj := (rc_add_zero w lo).mp Jl
    have hj := count_move w hJ Jj
    have so := byw_budget_zero w rule hJ ((ag_rows w Jj am_refl am_refl).mpr jg) gg lim ih scan
    obtain ⟨y,hy,jc⟩ := cd_mul w hj (count_mul w hJ hB JB)
    obtain ⟨z,Ay⟩ := plus A y
    obtain ⟨ε,_,JA⟩ := cd_mul w hJ hA
    have hz := count_add w hA hy Ay
    obtain ⟨ζ,_,jz⟩ := cd_mul w hj hz
    exact ⟨o,y,z,z,ε,ζ,am_move w (am_zero_right w (cd_axis w hJ)) am_refl (am_rev so) am_refl,
      jc,Ay,hz,((an_group w).reversible.toProbeSum.zero (ra_origin w) z).1,JA,jz,
      be_mono w hj ⟨y,hy,Ay⟩ (am_move w JA Jj am_refl am_refl) jz⟩
  intro l m hl prev lm k Jm g h i s kg gg hi lim ih scan
  obtain ⟨j,Jl⟩ := plus J l
  have hj := count_add w hJ hl Jl
  have jk := defect_assoc w Jl lm Jm
  have hk := rc_succ hj jk
  obtain ⟨L',_,kk⟩ := cd_mul w hk hk
  obtain ⟨r,x,v,u,y,z,hr,rl,rn,old,hv,xv,lv,lB,Ay,uz⟩ :=
    byw_budget_segment w data pos ha hb two three ta tb rule hk (roc_live w hj jk)
      ⟨m,rc_succ hl lm,roc_live w hl lm,Jm⟩ kk kg gg hi lim ih scan
  exact byw_budget_step w hJ hB JB hj jk kk (prev j Jl k L' r x jk kk hr rn rl old)
    hv xv lv lB Ay uz

/-- A charge per index of at most a/j³ + b/j on square block j,
    blank through block J, costs at most 3a + 3Jrb after multiplying
    the full scan through r² by J. All comparisons are cleared. -/
theorem byw_budget (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F)
    (pos : ∀ p z, rc_count Q e o p → ¬ SameRow Q p o → F p z → rc_count Q e o z)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) (hJ : rc_count Q e o J)
    (hR : rc_count Q e o r) (Jr : Within Q e o J r) (rr : am_mul Q e o r r n)
    (two : IntrinsicSum Q e e q) (three : IntrinsicSum Q q e t)
    (ta : am_mul Q e o t a A) (tb : am_mul Q e o t b B)
    (JB : am_mul Q e o J B c) (rc : am_mul Q e o r c d) (ad : IntrinsicSum Q A d u)
    (rule : BYwRule Q e o F a b J n)
    (scan : BOScan Q e o F o n s) (Js : am_mul Q e o J s v) : Within Q e o v u := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨g,rg⟩ := plus r e
  have hg := rc_succ hR rg
  obtain ⟨l,_,gr⟩ := cd_mul w hg hR
  obtain ⟨h,_,gg⟩ := cd_mul w hg hg
  obtain ⟨m,rs⟩ := plus r g
  have nl := ad_right w (an_group w) rg rr am_one_left gr
  have lh := ag_distrib w rg gr (am_one_right w (cd_axis w hg)) gg
  have nm : ¬ SameRow Q m o := fun mo => roc_live w hR rg
    (ro_proper w (roc_nonnegative w hR) (roc_nonnegative w hg)
      ((ag_rows w am_refl am_refl mo).mp rs)).2
  obtain ⟨x,y,z,δ,_,_,Jx,ry,Az,hd,xd,_⟩ :=
    byw_budget_prefix w data pos ha hb hJ two three ta tb JB rule Jr g h n s rg gg
      (count_mul w hR hR rr) (bo_inside w)
      ⟨m,count_add w hR hg rs,nm,az_rotate w nl rs lh⟩ scan
  have zu := (an_group w).single ((ag_rows w am_refl (am_congr w ry rc am_refl am_refl) am_refl).mp Az) ad
  exact ⟨δ,hd,(ag_rows w (am_congr w Jx Js am_refl am_refl) am_refl zu).mp xd⟩

#print axioms byw_budget_zero
#print axioms byw_budget_prefix
#print axioms byw_budget
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
