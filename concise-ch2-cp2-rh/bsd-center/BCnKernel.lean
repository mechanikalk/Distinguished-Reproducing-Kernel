import BCnStep
import BCnFirst
import BCnAbel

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- With b=d+1 and c=d+2, the exact second difference J satisfies
    |d b c J - 2 C(n)| ≤ 4 c n². The comparison is uniform in d. -/
theorem bcn_kernel (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (db : IntrinsicSum Q d e b) (bc : IntrinsicSum Q b e c)
    (hn : rc_count Q e o n)
    (read : BCnJ Q e o d b c n z) (vol : BCnC Q e o n t)
    (dc : am_mul Q e o d c u) (bu : am_mul Q e o b u l)
    (lz : am_mul Q e o l z x) (tt : IntrinsicSum Q t t y)
    (nn : am_mul Q e o n n s) (cs : am_mul Q e o c s j)
    (jj : IntrinsicSum Q j j k) (kk : IntrinsicSum Q k k h) :
    BCnGap Q e o x y h := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have hb := rc_succ hd db
  have nb := roc_live w hd db
  have hc := rc_succ hb bc
  have nc := roc_live w hb bc
  have hl := count_mul w hb (count_mul w hd hc dc) bu
  refine row_count_descent w (fun n => ∀ z t x y s j k h,
    BCnJ Q e o d b c n z → BCnC Q e o n t →
    am_mul Q e o l z x → IntrinsicSum Q t t y →
    am_mul Q e o n n s → am_mul Q e o c s j →
    IntrinsicSum Q j j k → IntrinsicSum Q k k h → BCnGap Q e o x y h)
    ?_ hn z t x y s j k h read vol lz tt nn cs jj kk
  intro n hn ih z t x y s j k h read vol lz tt nn cs jj kk
  rcases bds_bound w (.inl hn) hd with ⟨g,hg,ng,dg⟩|limit
  · obtain ⟨a,ha,ea⟩ := be_pos w hg ng
    have ab := an_swap w (defect_assoc w db ea dg)
    have data := bcn_abel_data w ha
    obtain ⟨X,dx⟩ := data.1 d hd nd
    obtain ⟨Y,by'⟩ := data.1 b hb nb
    obtain ⟨U,cu⟩ := data.1 c hc nc
    obtain ⟨A,ya⟩ := grp.reversible.onto Y X
    obtain ⟨R,ur⟩ := grp.reversible.onto U Y
    obtain ⟨Z,rz⟩ := grp.reversible.onto R A
    have first : BCnJ Q e o d b c a Z := ⟨X,Y,U,A,R,dx,by',cu,ya,ur,rz⟩
    obtain ⟨T,prev⟩ := bo_exists w (bo_sum_data w (bo_sum_data w (ba_ones w)))
      (rc_null am_refl) ha
    obtain ⟨F,lZ,_⟩ := am_total w (cd_axis w hl) Z
    obtain ⟨G,TT⟩ := plus T T
    obtain ⟨S,hS,aa⟩ := cd_mul w ha ha
    obtain ⟨J,_,cS⟩ := cd_mul w hc hS
    obtain ⟨K,JJ⟩ := plus J J
    obtain ⟨H,KK⟩ := plus K K
    have base := ih a ha ⟨b,hb,nb,ab⟩ Z T F G S J K H first prev lZ TT aa cS JJ KK
    obtain ⟨m,nm⟩ := plus n e
    obtain ⟨p,np⟩ := (bk_at_data w (ba_ones w) hn).1 d hd nd
    obtain ⟨q,mq⟩ := (bk_at_data w (ba_ones w) (rc_succ hn nm)).1 c hc nc
    obtain ⟨v,qv⟩ := grp.reversible.onto q p
    have move : BCnV Q e o d c n v := ⟨m,p,q,nm,np,mq,qv⟩
    obtain ⟨r,lv,_⟩ := am_total w (cd_axis w hl) v
    obtain ⟨i,hi,bn⟩ := cd_mul w hb hn
    obtain ⟨j₁,_,ci⟩ := cd_mul w hc hi
    obtain ⟨k₁,jj'⟩ := plus j₁ j₁
    obtain ⟨h₁,kk'⟩ := plus k₁ k₁
    obtain ⟨w₁,w₂,Tw,ww,gap⟩ := bcn_step w hd nd db bc ha ab prev vol move dc bu lv bn ci jj' kk'
    have Fr := ag_distrib w (bcn_shift w hd nd db bc ha ab first read move) lZ lv lz
    obtain ⟨D,Jj⟩ := plus J j₁
    obtain ⟨E,DD⟩ := plus D D
    obtain ⟨L,EE⟩ := plus E E
    have big := bcn_gap_add w base gap Fr (bp_grid w Tw Tw tt TT ww)
      (bp_grid w (bp_grid w Jj Jj DD JJ jj') (bp_grid w Jj Jj DD JJ jj') EE KK kk')
    obtain ⟨P,hP,an'⟩ := cd_mul w ha hn
    obtain ⟨Q',_,cP⟩ := cd_mul w hc hP
    have SP := be_mono w ha ⟨b,hb,ab⟩ aa an'
    have Dj := bds_harmonic_add w (be_mono w hc SP cS cP) (bo_inside w) Jj
      (ag_distrib w (ad_right w grp ab an' bn nn) cP ci cs)
    have Ek := bds_harmonic_add w Dj Dj DD jj
    exact bcn_gap_extent w (bds_harmonic_add w Ek Ek EE kk) big
  exact bcn_first w hd nd db bc hn limit read vol dc bu lz tt nn cs jj kk

#print axioms bcn_kernel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
