import BPReading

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


variable {g h A B C G H R S T U V W Y Z : X}

/-- For d = ru and t = u², the ordinate on the proposed line over z
    is u(r+mu). Test against the original probe above z. -/
theorem bc_factor (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (en : IntrinsicSum Q e n q)
    (curve : BSDCubic Q e o K L i p n c)
    (rz : ZRational Q e o z) (trace : BPTrace Q e o K L i p z T)
    (zt : IntrinsicSum Q z n t) (nt : ¬ SameRow Q t o)
    (uu : am_mul Q e o u u t) (ru : am_mul Q e o r u d)
    (mu : am_mul Q e o m u v) (rv : IntrinsicSum Q r v B) :
    BPCut Q e o n c m d z ↔ am_mul Q e o B B T := by
  have grp := an_group w
  have au := ad_axis w uu
  have at' := am_closed w uu au
  have av := am_closed w mu au
  have aB := an_sum_axis w (ad_axis w ru) av rv
  obtain ⟨Y,uB,_⟩ := am_total w au B
  obtain ⟨l,mt,_⟩ := am_total w (ad_axis w mu) t
  have uv := aq_comm w (am_compose w mu uu mt) au
  have line : BPLineAt Q e o n m d z Y :=
    ⟨t,l,zt,mt,ag_distrib w (an_swap w rv) uv (aq_comm w ru au) uB⟩
  obtain ⟨a,ea,read⟩ := trace
  have ra := az_diff_axis w am_unit (zr_axis w rz) ea
  obtain ⟨_,s,k,_,probe,ts,_,points,_⟩ := curve.2 a e a z t (ap_scalar w ra) ea zt
  obtain ⟨_,aa,_⟩ := am_total w ra a
  have law := fun h => hj_trace (t:=h) w kc lc hi hp pn aa en
  have tT := am_move w ts am_refl (grp.single ((law s).mp probe) ((law T).mp read)) am_refl
  refine (bp_transfer w line).trans ((points Y).trans ⟨?_,fun BB => rr_square_product w uu BB uB tT⟩)
  intro yy
  obtain ⟨C,BB,_⟩ := am_total w aB B
  obtain ⟨_,tc,_⟩ := am_total w at' C
  have eq := am_congr w (rr_square_product w uu BB uB tc) yy am_refl am_refl
  exact am_move w BB am_refl am_refl ((am_cancel w nt tc tT).mpr eq)

#print axioms bc_factor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
