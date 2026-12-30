import BYbReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P G : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C E H J N S T U V W Y Z : X} {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}
variable {R₀ : Prop}

/-- Put the first scan over (n+2)(n+1). With W = (n+2)(n+1)
    and J = (n+2)l, its cleared value is twice the mass times W
    plus l times the last total and J times the ordinary first sum.
    A common scalar multiplies every reading in this equality. -/
theorem byc_mean_law (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (hl : rc_count Q e o l) (cover : BACovers Q e o n l)
    (nb : IntrinsicSum Q n e b) (bc : IntrinsicSum Q b e c)
    (cb : am_mul Q e o c b W) (cl : am_mul Q e o c l J)
    (scan : BOScan Q e o (BSpSlice Q e o G l) o n x)
    (mass : BOScan Q e o (BCnPart Q e o G l) o n s)
    (total : BOTotal Q e o G n t) (first : BOScan Q e o G o n p)
    (zx : am_mul Q e o z x u) (zs : am_mul Q e o z s S)
    (zt : am_mul Q e o z t T) (zp : am_mul Q e o z p U) :
    ∃ d a h i j y, IntrinsicSum Q S S d ∧ am_mul Q e o W d a ∧
      am_mul Q e o l T h ∧ IntrinsicSum Q a h i ∧ am_mul Q e o J U j ∧
      am_mul Q e o W u y ∧ IntrinsicSum Q i j y := by
  have plus := (an_group w).reversible.toProbeSum.total
  have hb := rc_succ hn nb
  have rb := cd_axis w hb
  have rc := cd_axis w (rc_succ hb bc)
  have rl := cd_axis w hl
  have rz := ad_axis w zx
  obtain ⟨v,mean⟩ := bcn_average_read w data hn cover
  obtain ⟨r,q,g,k,P',R',lr,bq,vg⟩ := bcn_mean_first w data hl mean nb
  have lp := am_move w lr am_refl (bk_same w data P' first) am_refl
  have bx := am_move w bq am_refl (bcn_mean_equal w data am_refl R' scan) am_refl
  obtain ⟨D,ss⟩ := plus s s
  obtain ⟨B,bD,_⟩ := am_total w rb D
  obtain ⟨A,cB,_⟩ := am_total w rc B
  obtain ⟨H,lt,_⟩ := am_total w rl t
  obtain ⟨N,cv,_⟩ := am_total w rc v
  obtain ⟨V,cg,_⟩ := am_total w rc g
  obtain ⟨Y,ck,_⟩ := am_total w rc k
  have AH := bcn_mean w data hn nn hl mass mean total nb bc ss bD cv cB lt
  have NV := ag_distrib w vg cv cg ck
  obtain ⟨d,zD,_⟩ := am_total w rz D
  obtain ⟨a,zA,_⟩ := am_total w rz A
  obtain ⟨h,zH,_⟩ := am_total w rz H
  obtain ⟨i,zN,_⟩ := am_total w rz N
  obtain ⟨j,zV,_⟩ := am_total w rz V
  obtain ⟨y,zY,_⟩ := am_total w rz Y
  exact ⟨d,a,h,i,j,y,ag_distrib w ss zs zs zD,
    packet_commute w zD (am_compose w cb bD cB) zA,
    packet_commute w zt lt zH,ag_distrib w AH zA zH zN,
    packet_commute w zp (am_compose w cl lp cg) zV,
    packet_commute w zx (am_compose w cb bx ck) zY,ag_distrib w NV zN zV zY⟩

#print axioms byc_mean_law
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
