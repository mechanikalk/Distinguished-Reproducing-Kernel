import BWyPayExact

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

variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- At a prime power d, the earlier charge a is bounded by twice
    the present charge b, the successor charge c and the omitted
    column charge t. All four use the same clearing l. -/
theorem bwy_pay (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (hl : rc_count Q e o l)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o) (pd : am_mul Q e o p d m)
    (eq : BEEq Q e o p v z x u r) (ux : IntrinsicSum Q u y x)
    (box : Box Q e o v p)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (hc : rc_count Q e o c) (ht : rc_count Q e o t)
    (left : (rc_count Q e o y ∧ SameRow Q a o) ∨
      ∃ i s, am_mul Q e o l y i ∧ am_mul Q e o d a s ∧ IntrinsicSum Q i s o)
    (right : (rc_count Q e o x ∧ SameRow Q b o) ∨
      ∃ i s, am_mul Q e o l x i ∧ am_mul Q e o d b s ∧ IntrinsicSum Q i s o)
    (next : (rc_count Q e o z ∧ SameRow Q c o) ∨
      ∃ i s, am_mul Q e o l z i ∧ am_mul Q e o m c s ∧ IntrinsicSum Q i s o)
    (omit' : ∃ s, am_mul Q e o l r s ∧ am_mul Q e o m t s)
    (bb : IntrinsicSum Q b b i) (ic : IntrinsicSum Q i c j)
    (jt : IntrinsicSum Q j t k) : Within Q e o a k := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have hi := count_add w hb hb bb
  have hj := count_add w hi hc ic
  have hk := count_add w hj ht jt
  rcases left with ⟨_,ao⟩|⟨a₁,b₁,ly,da,ab⟩
  · exact ⟨k,hk,an_swap w ((rc_add_zero w ao).mpr am_refl)⟩
  have hm := count_mul w hp hd pd
  obtain ⟨q,pp⟩ := plus p p
  obtain ⟨h,y₁,x₁,g,hh,_,hq,py,hx,yr,xz⟩ := bwy_pay_exact w hp eq ux box pp
  obtain ⟨s,lr,mt⟩ := omit'
  obtain ⟨α,_,ma⟩ := cd_mul w hm ha
  obtain ⟨β,pA,_⟩ := am_total w (cd_axis w hp) a₁
  have cancelled := ag_distrib w ab pA (bhc_assoc w pd da ma) (am_zero_right w (cd_axis w hp))
  obtain ⟨γ,lx,_⟩ := am_total w (cd_axis w hl) x
  obtain ⟨δ,hδ,db⟩ := cd_mul w hd hb
  obtain ⟨η,charged⟩ := plus γ δ
  have hη := bws_pay_balance w hl am_one_left am_one_left lx db charged right
  obtain ⟨θ,lz,_⟩ := am_total w (cd_axis w hl) z
  obtain ⟨ι,_,mc⟩ := cd_mul w hm hc
  obtain ⟨κ,later⟩ := plus θ ι
  have hκ := bws_pay_balance w hl am_one_left am_one_left lz mc later next
  obtain ⟨μ,hγ,_⟩ := am_total w (cd_axis w hh) γ
  obtain ⟨ν,_,hδ'⟩ := cd_mul w hh hδ
  obtain ⟨ξ,hξ,hη'⟩ := cd_mul w hh hη
  obtain ⟨ρ,lg,_⟩ := am_total w (cd_axis w hl) g
  obtain ⟨σ,successor⟩ := plus ν ι
  obtain ⟨τ,total⟩ := plus ξ κ
  have pos := count_add w hξ hκ total
  have merged := bp_grid w (ag_distrib w charged hγ hδ' hη') later total
    (ag_distrib w xz (packet_commute w hx lx hγ) lz lg) successor
  obtain ⟨υ,paid⟩ := plus s σ
  have exact' := az_rotate w (ag_distrib w yr (packet_commute w py ly pA) lr lg) paid merged
  have lower := be_skip w (an_swap w cancelled) (an_swap w exact')
    ⟨τ,pos,(grp.reversible.toProbeSum.zero (ra_origin w) τ).1⟩
  obtain ⟨φ,_,mi⟩ := cd_mul w hm hi
  obtain ⟨χ,_,mj⟩ := cd_mul w hm hj
  obtain ⟨ψ,_,mk⟩ := cd_mul w hm hk
  have room := bwy_pay_room w hp hd hb pd pp hq db hδ' bb mi
  have first := bds_harmonic_add w room (bo_inside w) successor (ag_distrib w ic mi mc mj)
  exact be_order w hm (aq_live w pd np nd) ha hk ma mk (within_trans w lower
    (bds_harmonic_add w first (bo_inside w) (an_swap w paid) (ag_distrib w jt mj mt mk)))

#print axioms bwy_pay
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
