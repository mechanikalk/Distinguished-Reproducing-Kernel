import ThermalInnerIncrements

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Recover a common normalization from a raw mode coefficient.
    If r n=j and 1+r F=t^j then F=n M_j(t). -/
theorem thermal_raw_mean (w : rw_marked Q e o f M D P)
    (pr : ro_positive Q e o r) (pj : ro_positive Q e o j)
    (tj : rpow_at Q e o t j C) (rn : am_mul Q e o r n j)
    (an' : Aligned Q e n) (rf : am_mul Q e o r F p) (ep : IntrinsicSum Q e p C) :
    ∃ a, Aligned Q e a ∧ CountMean Q e o t j a ∧ am_mul Q e o n a F := by
  obtain ⟨a,ra,ja⟩ := thermal_count_mean w tj.1 (rpow_count tj) pj
  obtain ⟨z,nz,_⟩ := am_total w an' a
  obtain ⟨v,rv,_⟩ := am_total w (ad_axis w rf) z
  have zv : SameRow Q z F := by
    obtain ⟨c,y,tc,jy,ey⟩ := ja
    have yp := (an_group w).cancel ey ep (rpow_congr w tc tj am_refl am_refl)
    have yv := am_congr w jy (am_compose w rn nz rv) am_refl am_refl
    exact (am_cancel w pr.2 rv rf).mpr (am_trans (am_rev yv) yp)
  exact ⟨a,ra,ja,am_move w nz am_refl am_refl zv⟩

/-- Read the two actual losses and their raw counterparts through
    one pair of reciprocal coordinates. Both strict comparisons apply
    simultaneously to the same increment. -/
theorem thermal_interval_channels (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (nn : IntrinsicSum Q n n j)
    (pt : ro_positive Q e o t) (pu : ro_positive Q e o u)
    (et : ro_less Q e o e t) (ue : ro_less Q e o u e) (ut : am_mul Q e o u t e)
    (pj : ro_positive Q e o j) (pn : ro_positive Q e o n)
    (pk : ro_positive Q e o k) (cn : rc_count Q e o n)
    (jn : IntrinsicSum Q j n m) (mk : IntrinsicSum Q m k i)
    (jl : IntrinsicSum Q j l i) (kn : IntrinsicSum Q k n l)
    (tj : rpow_at Q e o t j C) (tm : rpow_at Q e o t m E) (ti : rpow_at Q e o t i H)
    (uk : rpow_at Q e o u k R) (ul : rpow_at Q e o u l S)
    (pq : ro_positive Q e o q) (qc : am_mul Q e o q C S)
    (qe : am_mul Q e o q E R) (qh : am_mul Q e o q H e)
    (ew : IntrinsicSum Q e g o) (sg : am_mul Q e o s G g) (rg : am_mul Q e o r W g)
    (raw : StepLoss Q e o E C G W A F)
    (ky : am_mul Q e o k Z n) (lb : am_mul Q e o l T n)
    (loss : StepLoss Q e o R S Z T Y B)
    (qa : am_mul Q e o q A X₁) (qf : am_mul Q e o q F X₂) :
    ro_less Q e o X₁ Y ∧ ro_less Q e o Y A ∧ ro_less Q e o X₂ B ∧ ro_less Q e o B F := by
  obtain ⟨r₁,r₂,I,eg,cw,wf,af,gi⟩ := raw
  obtain ⟨s₁,s₂,U,rz,st,tb,yb,zu⟩ := loss
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have ps := ro_rise w pr.1 (ro_unit w) three
  have pm := ro_rise w pj.1 pn jn
  have pl := ro_rise w pk.1 pn kn
  have rn := (ri_double w two).mpr nn
  have sn : am_mul Q e o s n m := by
    obtain ⟨i',si,_⟩ := am_total w (ad_axis w sg) n
    exact am_move w si am_refl am_refl
      ((an_group w).single (ad_right w (an_group w) three rn am_one_left si) jn)
  have an' := am_star_axis w (ro_self w pn.1)
  obtain ⟨p₁,rf,ep₁⟩ := thermal_raw_mode w ew rg cw wf
  obtain ⟨p₂,si,ep₂⟩ := thermal_raw_mode w ew sg eg gi
  obtain ⟨a,ra,ja,na⟩ := thermal_raw_mean w pr pj tj rn an' rf ep₁
  obtain ⟨b,rb,mb,nb⟩ := thermal_raw_mean w ps pm tm sn an' si ep₂
  obtain ⟨x,p,kx,rp,nx,_⟩ := thermal_average w pn pk.2 ky rz zu
  obtain ⟨y,h,ly,sh,ny,_⟩ := thermal_average w pn pl.2 lb st tb
  obtain ⟨xy,bf⟩ := thermal_inner_increments w pt pu et ue ut pj pn pk cn jn kn uk ul
    ja mb na nb kx rp nx ly sh ny af yb
  obtain ⟨ay,fb⟩ := thermal_outer_increments w pt et pj pn pk cn (rpow_count uk)
    jn mk jl kn tj tm ti pq qc qe qh ja mb ra rb na nb kx rp nx ly sh ny af yb qa qf
  exact ⟨ay,xy,fb,bf⟩

#print axioms thermal_raw_mean
#print axioms thermal_interval_channels
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
