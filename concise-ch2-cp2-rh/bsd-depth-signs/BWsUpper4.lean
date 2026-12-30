import BWsUpper3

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

/-- Feed the weighted sum and the single endpoint into the exact
    signed mean identity. Both are measured on the same G. -/
theorem bws_upper_mean (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G)
    (two : IntrinsicSum Q e e i) (four : am_mul Q e o i i p)
    (hk : rc_count Q e o k) (ik : am_mul Q e o i k j) (pj : am_mul Q e o p j m)
    (hn : rc_count Q e o n) (nn' : ¬ SameRow Q n o)
    (hl : rc_count Q e o l) (hd : rc_count Q e o d) (ld : Within Q e o l d)
    (mass : BOScan Q e o (BCnPart Q e o G l) o n s)
    (mean : BOTotal Q e o (BSpSlice Q e o G l) n a)
    (ms : am_mul Q e o m s g) (cost : Box Q e o g d)
    (last : ∀ x u v, BOTotal Q e o G n x → am_mul Q e o j x u →
      am_mul Q e o n n v → Box Q e o u v)
    (nd : am_mul Q e o n d r) (ka : am_mul Q e o k a r₁) :
    Box Q e o r₁ r := by
  have plus := (an_group w).reversible.toProbeSum.total
  have hj := count_mul w (rc_succ (count_one w) two) hk ik
  have ha := (bcn_enlarge w data hn hl (count_one w)
    (show am_mul Q e o e l l from am_one_left) mean
    (show am_mul Q e o e a a from am_one_left)).1
  obtain ⟨b,nb⟩ := plus n e
  obtain ⟨c,bc⟩ := plus b e
  have hb := rc_succ hn nb
  have hc := rc_succ hb bc
  obtain ⟨t,ss⟩ := plus s s
  obtain ⟨u,bt,_⟩ := am_total w (cd_axis w hb) t
  obtain ⟨v,ca,_⟩ := am_total w (cd_axis w hc) a
  obtain ⟨y,cu,_⟩ := am_total w (cd_axis w hc) u
  obtain ⟨x,total⟩ := bo_exists w (bo_sum_data w data) (rc_null am_refl) hn
  obtain ⟨z,lx,_⟩ := am_total w (cd_axis w hl) x
  have yz := bcn_mean w data hn nn' hl mass mean total nb bc ss bt ca cu lx
  obtain ⟨U,ju,_⟩ := am_total w (cd_axis w hj) u
  have dn := aq_comm w nd (cd_axis w hd)
  have lead := bcn_lead w two four hn nn' nb hd hj pj (bcn_whole w data mass) ss bt ju ms dn cost
  obtain ⟨V,jx,_⟩ := am_total w (cd_axis w hj) x
  obtain ⟨N,_,nn⟩ := cd_mul w hn hn
  exact bws_upper_end w hn hl hd ld nb bc two hk ik ha ka ca cu lx yz
    nn dn ju jx lead (last x V N total jx nn)

#print axioms bws_upper_mean
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
