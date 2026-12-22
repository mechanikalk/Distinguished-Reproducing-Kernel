import AbcCommonLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f c d k n : X}

/-- Search the rows strictly below n. A successful test keeps its
    witness, and a negative scan excludes every name for each row. -/
theorem abc_quiet_scan (w : rw_marked Q e o f M D P)
    (T : X → Prop) (test : ∀ i, rc_count Q e o i → T i ∨ ¬ T i)
    (move : ∀ i j, rc_count Q e o i → rc_count Q e o j → SameRow Q i j → T i → T j)
    (hn : rc_count Q e o n) :
    (∃ i, rc_count Q e o i ∧ Smaller Q e o i n ∧ T i) ∨
      ∀ i, rc_count Q e o i → Smaller Q e o i n → ¬ T i := by
  let G := ∃ i, rc_count Q e o i ∧ Smaller Q e o i n ∧ T i
  let R := fun i => rc_count Q e o i → Smaller Q e o i n → ¬ T i
  have carry : ∀ i j, SameRow Q i j → R i → R j := by
    rintro i j ij no hj ⟨g,hg,ng,jg⟩ yes
    have hi := count_move w hj (am_rev ij)
    exact no hi ⟨g,hg,ng,(ag_rows w ij am_refl am_refl).mpr jg⟩
      (move j i hj hi (am_rev ij) yes)
  have probe : ∀ i, rc_count Q e o i → G ∨ R i := by
    intro i hi
    rcases abc_order w hn hi with ni|lt
    · exact .inr (fun _ small => (read_no_back w small ni).elim)
    rcases test i hi with yes|no
    · exact .inl ⟨i,hi,lt,yes⟩
    exact .inr (fun _ _ => no)
  rcases cd_scan w hn G R carry probe with hit|all
  · exact .inl hit
  right
  intro i hi small
  have le : Within Q e o i n := by
    obtain ⟨g,hg,_,ig⟩ := small
    exact ⟨g,hg,ig⟩
  exact all i hi le hi small

/-- Changing the height row preserves the original exponent and
    base. Transport the zero reading by its divisibility witness. -/
theorem abc_quiet_move (w : rw_marked Q e o f M D P)
    (hc : rc_count Q e o c) (hd : rc_count Q e o d) (cd : SameRow Q c d)
    (pick : AbcEarlyHeight Q e o k c) : AbcEarlyHeight Q e o k d := by
  obtain ⟨a,b,s,l,x,y,j,ha,hb,na,nb,sum,hs,ns,kl,ck,sl,yx,nj,pass⟩ := pick
  obtain ⟨z,u,sz,au,za,zb,zc,ub⟩ := pass
  have add := (ag_rows w am_refl am_refl cd).mp sum
  have nd := abc_add_live w ha hb na add
  obtain ⟨q,hq,cq⟩ := residue_zero_dvd w hc zc
  have oz := ((an_group w).reversible.toProbeSum.zero (ra_origin w) z).1
  have zd := residue_symm (residue_add_multiple w (rc_null am_refl) hd nd hq
    (am_move w cq cd am_refl am_refl) oz)
  exact ⟨a,b,s,l,x,y,j,ha,hb,na,nb,add,hs,ns,kl,rpow_move w ck cd am_refl am_refl,
    sl,yx,nj,z,u,sz,au,za,zb,zd,ub⟩

/-- A first summand below c determines the other summand. Test the
    gcd and compare the two powers once, using uniqueness to exclude
    every alternative choice of product, radical and power rows. -/
theorem abc_quiet_decide (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (hc : rc_count Q e o c) :
    AbcEarlyHeight Q e o k c ∨ ¬ AbcEarlyHeight Q e o k c := by
  let T := fun i => ∃ a b d n r l x y, SameRow Q i a ∧ SameRow Q d c ∧
    AbcPoint Q e o a b d n r ∧ IntrinsicSum Q k e l ∧
    rpow_at Q e o d k x ∧ rpow_at Q e o r l y ∧ Smaller Q e o y x
  have move : ∀ i j, rc_count Q e o i → rc_count Q e o j → SameRow Q i j → T i → T j := by
    rintro i j _ _ ij ⟨a,b,d,n,r,l,x,y,ia,rest⟩
    exact ⟨a,b,d,n,r,l,x,y,am_trans (am_rev ij) ia,rest⟩
  have test : ∀ i, rc_count Q e o i → T i ∨ ¬ T i := by
    intro i hi
    rcases hs_row_cases w i o with io|ni
    · right
      rintro ⟨a,b,d,n,r,l,x,y,ia,_,point,_⟩
      exact point.2.2.1 (am_trans (am_rev ia) io)
    rcases abc_order w hc hi with ci|⟨b,hb,nb,sum⟩
    · right
      rintro ⟨a,b,d,n,r,l,x,y,ia,dc,point,_⟩
      have ib := (ag_rows w (am_rev ia) am_refl dc).mp point.2.2.2.2.2.1
      exact read_no_back w ⟨b,point.2.1,point.2.2.2.1,ib⟩ ci
    obtain ⟨g,gcd⟩ := count_gcd w hi hb
    rcases hs_row_cases w g e with ge|ne
    · have cop : CountCoprime Q e o i b := by
        intro h hh hi' hb'
        obtain ⟨u,hu,hu'⟩ := count_greatest w gcd hh hi' hb'
        exact (factor_one w hh hu (am_move w hu' am_refl am_refl ge)).1
      obtain ⟨d,n,r,point⟩ := abc_point_exists w hi hb ni nb cop
      have dc := (an_group w).single point.2.2.2.2.2.1 sum
      obtain ⟨x,y,_,⟨dk,⟨l,kl,rl⟩,_⟩,hx,hy,_⟩ :=
        abc_reading_exists w point hk (count_one w) (am_one_live w)
      rcases abc_order w hx hy with xy|yx
      · right
        rintro ⟨a,B,C,N,R,L,U,V,ia,Cc,other,kL,Ck,RL,VU⟩
        have iB := (ag_rows w (am_rev ia) am_refl Cc).mp other.2.2.2.2.2.1
        have bB := (an_group w).cancel sum iB am_refl
        obtain ⟨dC,_,rR⟩ := abc_point_unique w point other ia bB
        have xU := rpow_congr w dk Ck dC am_refl
        have yV := rpow_congr w rl RL rR ((an_group w).single kl kL)
        obtain ⟨u,hu,xu⟩ := xy
        exact read_no_back w VU ⟨u,hu,(ag_rows w xU am_refl yV).mp xu⟩
      exact .inl ⟨i,b,d,n,r,l,x,y,am_refl,dc,point,kl,dk,rl,yx⟩
    right
    rintro ⟨a,B,d,n,r,l,x,y,ia,dc,point,_⟩
    have iB := (ag_rows w (am_rev ia) am_refl dc).mp point.2.2.2.2.2.1
    have bB := (an_group w).cancel sum iB am_refl
    exact ne (point.2.2.2.2.1 g gcd.1 (cd_move w gcd.2.1 am_refl ia)
      (cd_move w gcd.2.2.1 am_refl bB))
  rcases abc_quiet_scan w T test move hc with found|none
  · obtain ⟨_,_,_,a,b,d,n,r,l,x,y,_,dc,point,kl,dk,rl,yx⟩ := found
    exact .inl (abc_quiet_move w (abc_positive w point).1 hc dc
      ((abc_common_height w).mpr ⟨a,b,n,r,l,x,y,point,kl,dk,rl,yx⟩))
  right
  intro pick
  obtain ⟨a,b,n,r,l,x,y,point,kl,ck,rl,yx⟩ := (abc_common_height w).mp pick
  exact none a point.1 ⟨b,point.2.1,point.2.2.2.1,point.2.2.2.2.2.1⟩
    ⟨a,b,c,n,r,l,x,y,am_refl,am_refl,point,kl,ck,rl,yx⟩

#print axioms abc_quiet_scan
#print axioms abc_quiet_move
#print axioms abc_quiet_decide
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
