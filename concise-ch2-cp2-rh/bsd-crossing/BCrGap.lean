import BCrEdge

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

/-- If the unspent amount g satisfies a·g ≥ v and b=a+2, the
    inequality ab·t ≤ 2v pays t and leaves b·(g−t) ≥ v. -/
theorem bcr_gap (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o) (hg : rc_count Q e o g)
    (ht : rc_count Q e o t) (two : IntrinsicSum Q e e p) (ab : IntrinsicSum Q a p b)
    (ag : am_mul Q e o a g s) (vs : Within Q e o v s)
    (limit : ∀ x y z, am_mul Q e o b t x → am_mul Q e o a x y →
      IntrinsicSum Q v v z → Within Q e o y z) :
    ∃ h r, rc_count Q e o h ∧ IntrinsicSum Q t h g ∧ am_mul Q e o b h r ∧
      Within Q e o v r := by
  have hp := rc_succ (count_one w) two
  have hb := count_add w ha hp ab
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨x,hx,bt⟩ := cd_mul w hb ht
  obtain ⟨y,_,ax⟩ := cd_mul w ha hx
  obtain ⟨z,vv⟩ := plus v v
  obtain ⟨l,hl,pg⟩ := cd_mul w hp hg
  obtain ⟨m,_,al⟩ := cd_mul w ha hl
  have ss := ag_distrib w ((ri_double w two).mp pg) ag ag al
  have xl := be_order w ha na hx hl ax al
    (within_trans w (limit x y z bt ax vv) (bds_harmonic_add w vs vs vv ss))
  obtain ⟨i,_,pt⟩ := cd_mul w hp ht
  have ix := be_mono w ht ⟨a,ha,an_swap w ab⟩
    (aq_comm w pt (cd_axis w ht)) (aq_comm w bt (cd_axis w ht))
  obtain ⟨h,hh,th⟩ := be_order w hp (ri_two_live w two) ht hg pt pg (within_trans w ix xl)
  obtain ⟨r,_,br⟩ := cd_mul w hb hh
  obtain ⟨j,_,bg⟩ := cd_mul w hb hg
  obtain ⟨u,vx⟩ := plus v x
  exact ⟨h,r,hh,th,br,be_skip w vx (an_swap w (ag_distrib w th bt br bg))
    (bds_harmonic_add w vs xl vx (ad_right w grp ab ag pg bg))⟩

/-- At spacing i, subtract k times the squared quotient. -/
theorem bcr_pay (w : rw_marked Q e o f M D P)
    (hi : rc_count Q e o i) (ha : rc_count Q e o a) (na : ¬ SameRow Q a o)
    (hk : rc_count Q e o k) (hq : rc_count Q e o q) (hn : rc_count Q e o n)
    (ii : IntrinsicSum Q i i d) (ad : IntrinsicSum Q a e d) (db : IntrinsicSum Q d e b)
    (iq : am_mul Q e o i q l) (ln : Within Q e o l n)
    (qq : am_mul Q e o q q r) (kr : am_mul Q e o k r t)
    (nn : am_mul Q e o n n s) (ks : am_mul Q e o k s u) (uu : IntrinsicSum Q u u v)
    (hg : rc_count Q e o g) (ag : am_mul Q e o a g y) (vy : Within Q e o v y) :
    ∃ h z, rc_count Q e o h ∧ IntrinsicSum Q t h g ∧ am_mul Q e o b h z ∧
      Within Q e o v z := by
  obtain ⟨p,two⟩ := (an_group w).reversible.toProbeSum.total e e
  refine bcr_gap w ha na hg (count_mul w hk (count_mul w hq hq qq) kr)
    two (az_rotate w ad two db) ag vy ?_
  exact fun _ _ _ bt ax vv =>
    bcr_edge w hi ha hk hq hn ii ad db iq ln qq kr nn ks uu vv bt ax

#print axioms bcr_gap
#print axioms bcr_pay
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
