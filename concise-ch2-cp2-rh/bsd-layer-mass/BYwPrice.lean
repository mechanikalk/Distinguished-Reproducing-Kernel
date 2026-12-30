import BYwPrime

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

/-- After reserving c of the common clearing L, a unit of the old
    guarantee pays for one prime step. The two powers are used together. -/
theorem byw_price (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (root : BWnRoot Q e o p r)
    (hk : rc_count Q e o k) (hc : rc_count Q e o c)
    (ha : rc_count Q e o a) (hv : rc_count Q e o v)
    (kl : am_mul Q e o k l t) (rc : am_mul Q e o r c t)
    (kr : am_mul Q e o k r d) (vd : IntrinsicSum Q v d z)
    (pz : Within Q e o p z) (ac : IntrinsicSum Q a c b)
    (bl : Within Q e o b l) (pa : am_mul Q e o p a x)
    (vb : am_mul Q e o v b y) : Within Q e o x y := by
  obtain ⟨i,rr,le⟩ := root.2.1
  obtain ⟨u,_,pc⟩ := cd_mul w hp hc
  obtain ⟨s,_,pb⟩ := cd_mul w hp (count_add w ha hc ac)
  have hd := count_mul w hk root.1 kr
  obtain ⟨g,dl,_⟩ := am_total w (cd_axis w hd) l
  obtain ⟨j,_,db⟩ := cd_mul w hd (count_add w ha hc ac)
  obtain ⟨h,add⟩ := (an_group w).reversible.toProbeSum.total y j
  have rt := bhc_assoc w (aq_comm w kr (cd_axis w root.1)) kl dl
  have ic := am_compose w rr rc rt
  have ju := within_trans w (be_mono w hd bl db dl)
    (be_mono w hc le (aq_comm w ic (cd_axis w hc)) (aq_comm w pc (cd_axis w hc)))
  obtain ⟨m,yu⟩ := (an_group w).reversible.toProbeSum.total y u
  have hb := count_add w ha hc ac
  obtain ⟨n,_,mul⟩ := cd_mul w (count_add w hv hd vd) hb
  have eq := (an_group w).single add (ad_right w (an_group w) vd vb db mul)
  have sh := be_mono w hb pz (aq_comm w pb (cd_axis w hb))
    (aq_comm w (am_move w mul am_refl am_refl (am_rev eq)) (cd_axis w hb))
  exact bmo_loss_cancel w (ag_distrib w ac pa pc pb) yu
    (within_trans w sh (bds_harmonic_add w (bo_inside w) ju add yu))

#print axioms byw_price
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
