import BMagBounds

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

/-- After j doublings, jL + qv ≤ cL + qu, with c fixed before choosing L. -/
def BMagLead (Q : X → X → Prop) (e o q c j l u v : X) : Prop :=
  ∃ a b d h x y, am_mul Q e o j l a ∧ am_mul Q e o c l b ∧
    am_mul Q e o q v d ∧ am_mul Q e o q u h ∧
    IntrinsicSum Q a d x ∧ IntrinsicSum Q b h y ∧ Within Q e o x y

/-- One new clearing fits in the difference between the two increments. -/
theorem bmag_grow (w : rw_marked Q e o f M D P) {u' v' : X}
    (hq : rc_count Q e o q) (hl : rc_count Q e o l)
    (hj : rc_count Q e o j) (jj : IntrinsicSum Q j e k)
    (hu : rc_count Q e o u') (hv : rc_count Q e o v')
    (prev : BMagLead Q e o q c j l u v)
    (ud : IntrinsicSum Q u d u') (va : IntrinsicSum Q v a v')
    (qd : am_mul Q e o q d z) (qa : am_mul Q e o q a t)
    (ll : IntrinsicSum Q l l r) (rz : Within Q e o r z) (tl : Within Q e o t l) :
    BMagLead Q e o q c k l u' v' := by
  obtain ⟨b,h,i,g,x,y,jl,cl,qv,qu,bi,hg,xy⟩ := prev
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨b',hb',kl⟩ := cd_mul w (rc_succ hj jj) hl
  obtain ⟨i',_,qv'⟩ := cd_mul w hq hv
  obtain ⟨g',_,qu'⟩ := cd_mul w hq hu
  obtain ⟨x',sum⟩ := plus b' i'
  obtain ⟨y',tail⟩ := plus h g'
  have bl := ag_distrib w jj (aq_comm w jl (cd_axis w hl))
    (am_one_right w (cd_axis w hl)) (aq_comm w kl (cd_axis w hl))
  have it := ag_distrib w va qv qa qv'
  have gz := ag_distrib w ud qu qd qu'
  obtain ⟨p,lt⟩ := plus l t
  have pr := bds_harmonic_add w (bo_inside w) tl lt ll
  exact ⟨b',h,i',g',x',y',kl,cl,qv',qu',sum,tail,
    bds_harmonic_add w xy (within_trans w pr rz)
      (bp_grid w bl it sum bi lt) (defect_assoc w hg gz tail)⟩

/-- At j = c + 1 the cleared comparison u ≤ v is impossible. -/
theorem bmag_stop (w : rw_marked Q e o f M D P)
    (hq : rc_count Q e o q) (hl : rc_count Q e o l) (nl : ¬ SameRow Q l o)
    (hc : rc_count Q e o c) (cj : IntrinsicSum Q c e j)
    (lead : BMagLead Q e o q c j l u v) (uv : Within Q e o u v) : False := by
  obtain ⟨a,b,d,h,x,y,jl,cl,qv,qu,ad,bh,xy⟩ := lead
  obtain ⟨z,bd⟩ := (an_group w).reversible.toProbeSum.total b d
  have ab := be_skip w ad bd
    (within_trans w xy (bds_harmonic_add w (bo_inside w) (be_mono w hq uv qu qv) bh bd))
  exact read_no_back w ⟨e,count_one w,am_one_live w,cj⟩
    (be_order w hl nl (rc_succ hc cj) hc (aq_comm w jl (cd_axis w hl))
      (aq_comm w cl (cd_axis w hl)) ab)

#print axioms BMagLead
#print axioms bmag_grow
#print axioms bmag_stop
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
