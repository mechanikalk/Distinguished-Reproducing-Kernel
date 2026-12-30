import BWsPay1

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

/-- The original prime grid fixes h = p − v between zero and twice p. The two
    adjacent passes then satisfy p y + r = h x + z on this column. -/
theorem bwy_pay_exact (w : rw_marked Q e o f M D P) (hp : rc_count Q e o p)
    (eq : BEEq Q e o p v z x u r) (ux : IntrinsicSum Q u y x)
    (box : Box Q e o v p) (pp : IntrinsicSum Q p p q) :
    ∃ h b c g, rc_count Q e o h ∧ IntrinsicSum Q v h p ∧ Within Q e o h q ∧
      am_mul Q e o p y b ∧ am_mul Q e o h x c ∧
      IntrinsicSum Q b r g ∧ IntrinsicSum Q c z g := by
  have grp := an_group w
  obtain ⟨h,hh,vh⟩ := bk_upper w box
  obtain ⟨n,vn⟩ := grp.reversible.onto v o
  have hq := bds_harmonic_add w (bo_inside w) (bk_upper w (be_neg w vn box))
    (ro_back w (an_swap w vh) vn) pp
  obtain ⟨i,j,s,pu,vx,zi,rj⟩ := eq
  obtain ⟨b,py,_⟩ := am_total w (cd_axis w hp) y
  obtain ⟨c,hx,_⟩ := am_total w (cd_axis w hh) x
  obtain ⟨t,px,_⟩ := am_total w (cd_axis w hp) x
  obtain ⟨g,zc⟩ := grp.reversible.toProbeSum.total z c
  obtain ⟨a,sb⟩ := grp.reversible.toProbeSum.total s b
  have zt := az_rotate w zi (ag_distrib w ux pu py px) sb
  have gj := defect_assoc w zc (ad_right w grp (an_swap w vh) hx vx px) zt
  exact ⟨h,b,c,g,hh,vh,hq,py,hx,az_difference w sb (an_swap w gj) (an_swap w rj),
    an_swap w zc⟩

/-- The charge b at d costs at most two copies at the common
    denominator m = p d, since h is at most p+p. -/
theorem bwy_pay_room (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (hd : rc_count Q e o d) (hb : rc_count Q e o b)
    (pd : am_mul Q e o p d m) (pp : IntrinsicSum Q p p q)
    (hq : Within Q e o h q) (db : am_mul Q e o d b r)
    (hr : am_mul Q e o h r s) (bb : IntrinsicSum Q b b i)
    (mi : am_mul Q e o m i t) : Within Q e o s t := by
  have hm := count_mul w hp hd pd
  have rr := cd_axis w (count_mul w hd hb db)
  obtain ⟨a,_,mb⟩ := cd_mul w hm hb
  obtain ⟨c,_,qr⟩ := cd_mul w (count_add w hp hp pp) (count_mul w hd hb db)
  have pr := bhc_assoc w pd db mb
  have ct := (an_group w).single (ad_right w (an_group w) pp pr pr qr)
    (ag_distrib w bb mb mb mi)
  exact be_mono w (count_mul w hd hb db) hq (aq_comm w hr rr)
    (am_move w (aq_comm w qr rr) am_refl am_refl ct)

#print axioms bwy_pay_exact
#print axioms bwy_pay_room
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
