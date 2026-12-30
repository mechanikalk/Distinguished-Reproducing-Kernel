import OPFreeEqual

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Compare (1+g)^h and (1+rl)^j modulo r² when 2g=rs and
    s is one modulo r. Cancelling one copy of r leaves h ≡ 2jl. -/
theorem op_linear_compare (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (rr : am_mul Q e o r r t)
    (hg : rc_count Q e o g) (rg : CountDvd Q e o r g) (eg : IntrinsicSum Q e g x)
    (hs : rc_count Q e o s) (se : CongruentCount Q e o r s e)
    (rs : am_mul Q e o r s p) (gg : IntrinsicSum Q g g p)
    (hl : rc_count Q e o l) (rl : am_mul Q e o r l u) (eu : IntrinsicSum Q e u y)
    (xh : rpow_at Q e o x h a) (yj : rpow_at Q e o y j b)
    (jl : am_mul Q e o j l v) (vv : IntrinsicSum Q v v z)
    (ab : CongruentCount Q e o t a b) : CongruentCount Q e o r h z := by
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  have ht := count_mul w hr.1 hr.1 rr
  have nt := aq_live w rr hr.2.1 hr.2.1
  have hh := rpow_count xh
  have hj := rpow_count yj
  obtain ⟨c,hc,gh⟩ := cd_mul w hg hh
  obtain ⟨m,ec⟩ := plus e c
  have left := op_square_linear w hr rr hg rg eg xh gh ec
  have hu := count_mul w hr.1 hl rl
  obtain ⟨n,hn,uj⟩ := cd_mul w hu hj
  obtain ⟨i,en⟩ := plus e n
  have right := op_square_linear w hr rr hu ⟨l,hl,rl⟩ eu yj uj en
  have mi := residue_trans w ht (residue_symm left) (residue_trans w ht ab right)
  have cn := op_residue_back w ht nt hc hn (an_swap w ec) (an_swap w en) mi
  obtain ⟨k,hk,sh⟩ := cd_mul w hs hh
  obtain ⟨d,_,rk⟩ := cd_mul w hr.1 hk
  have cc := ad_right w law gg gh gh (am_compose w rs sh rk)
  have rv := op_reassociate w rl (aq_comm w jl (cd_axis w hl)) uj
  have hv := count_mul w hj hl jl
  have hz := count_add w hv hv vv
  obtain ⟨d',_,rz⟩ := cd_mul w hr.1 hz
  have nn := ag_distrib w vv rv rv rz
  have kz := op_square_cancel w hr rr hk hz rk rz (residue_add w ht nt cn cn cc nn)
  have kh := residue_mul_right w hr.1 hr.2.1 se hh sh am_one_left
  exact residue_trans w hr.1 (residue_symm kh) kz

#print axioms op_linear_compare
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
