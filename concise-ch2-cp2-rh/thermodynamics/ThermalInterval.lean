import ThermalRawShell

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

/-- At equal form diagonals the unweighted losses agree, regardless
    of which points or scalar representatives were used to read them. -/
theorem thermal_same_shell (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (row : ShellRow Q e o K L x h t d c j) (row' : ShellRow Q e o K L z H T E C J)
    (first : StepLoss Q e o d c Y B A F) (last : StepLoss Q e o E C Y B G N)
    (same : SameRow Q h H) : SameRow Q A G ∧ SameRow Q F N := by
  obtain ⟨_,hh,hc,_⟩ := thermal_coefficients w k' l' row
  obtain ⟨_,HH,HC,_⟩ := thermal_coefficients w k' l' row'
  have cc := am_congr w hh HH same same
  have dd := am_congr w hc HC same cc
  obtain ⟨p,q,i,dy,cb,qf,af,pi⟩ := first
  have moved : StepLoss Q e o E C Y B A F :=
    ⟨p,q,i,am_move w dy dd am_refl am_refl,am_move w cb cc am_refl am_refl,qf,af,pi⟩
  obtain ⟨_,_,_,only⟩ := thermal_step_loss w (ad_axis w row'.2.2.2.1)
    (am_closed w HH (ad_axis w HH)) Y B
  obtain ⟨aa,ff⟩ := only _ _ moved
  obtain ⟨gg,nn⟩ := only _ _ last
  exact ⟨am_trans aa (am_rev gg),am_trans ff (am_rev nn)⟩

/-- Every strict interval of form diagonals has a measured nonzero
    quotient shell. Transporting its losses gives the exact differences
    of the cumulative readings at the endpoints. -/
theorem thermal_interval (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (eu : IntrinsicSum Q e u o) (sy : am_mul Q e o s Y u) (rb : am_mul Q e o r B u)
    (row : ShellRow Q e o K L x h t d c j) (row' : ShellRow Q e o K L z H T E C J)
    (first : StepLoss Q e o d c Y B A F) (last : StepLoss Q e o E C Y B G N)
    (lt : ro_less Q e o h H) :
    ∃ y k v a b i p q m n l g, ShellRow Q e o K L y k v a b i ∧ ¬ SameRow Q y o ∧
      am_mul Q e o h k H ∧ StepLoss Q e o a b Y B p q ∧
      am_mul Q e o d p m ∧ am_mul Q e o j q n ∧ am_mul Q e o c q l ∧
      IntrinsicSum Q m n g ∧ IntrinsicSum Q A g G ∧ IntrinsicSum Q F l N ∧
      ro_positive Q e o g ∧ ro_positive Q e o l := by
  have ph := compact_positive w row.1
  obtain ⟨k,_,hk,_⟩ := thermal_divide w ph (compact_positive w row'.1)
  have high := (ro_dilate w ph (am_one_right w (ad_axis w hk)) hk).mpr lt
  obtain ⟨i',pi',ei⟩ := high
  obtain ⟨y,hy⟩ := (shell_compact_range w).mpr ⟨i',ei,pi'.1⟩
  obtain ⟨a,ka,_⟩ := (compact_entries w k').2.2 y
  obtain ⟨w',v,b,i,next,_⟩ := thermal_probe w k' l' ka
  have kw := hs_unique w hy next.1
  have hw := am_move w hk am_refl kw am_refl
  obtain ⟨r',yy,_⟩ := ap_total w y y
  have er := (shell_equations (m:=o) w yy).1.mp hy
  have ny : ¬ SameRow Q y o := fun yo => pi'.2 (am_trans ((an_group w).cancel ei er am_refl)
    ((ah_anisotropic w yy).mpr yo))
  obtain ⟨_,p,q,_,loss,_,_,live,_⟩ := thermal_raw_shell w k' l' two three eu sy rb next
  obtain ⟨pp,pq⟩ := live ny
  obtain ⟨z',H',T',E',C',J',joined,hk',_,da,cb,_⟩ := thermal_step w k' l' row next
  obtain ⟨_,hh,hc,cj⟩ := thermal_coefficients w k' l' row
  obtain ⟨G',N',m,n,l,g,dp,jq,cq,mn,ag,fl,prod⟩ :=
    thermal_loss_product w cj da cb first loss
  have same := am_congr w hk' hw am_refl am_refl
  obtain ⟨gg,nn⟩ := thermal_same_shell w k' l' joined row' prod last same
  have pc := ro_times w ph ph hh
  have pd := ro_times w ph pc hc
  obtain ⟨t',xx,_⟩ := ap_total w x x
  have et := (shell_equations (m:=o) w xx).1.mp row.1
  obtain ⟨j',ct,_⟩ := am_total w (ad_axis w cq) t'
  have jj := (an_group w).cancel (ag_distrib w et (am_one_right w (ad_axis w cq)) ct
    (aq_comm w hc (ad_axis w cq))) cj am_refl
  have nj := ro_transport w (ro_product w pc.1 (ro_diag w xx) ct) jj
  have pg := ro_rise w (ro_product w nj pq.1 jq) (ro_times w pd pp dp) (an_swap w mn)
  exact ⟨y,w',v,a,b,i,p,q,m,n,l,g,next,ny,hw,loss,dp,jq,cq,mn,
    (ag_rows w am_refl am_refl gg).mp ag,(ag_rows w am_refl am_refl nn).mp fl,
    pg,ro_times w pc pq cq⟩

#print axioms thermal_same_shell
#print axioms thermal_interval
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
