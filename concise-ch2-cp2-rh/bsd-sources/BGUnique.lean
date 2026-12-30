import BGExchange
import BGSign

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


variable {g h A B C D' E F G H J R S T U V W Y Z : X}

/-- The two outputs of a putative inverse have to give the same
    square of the anchor slope. The trace here is measured at the
    common tangent output, not at either input. -/
theorem bg_unique (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (curve : BSDCubic Q e o K L i p n c)
    (nn : am_mul Q e o n n j) (qj : am_mul Q e o q j k)
    (first : BGSource Q e o c x U z) (last : BGSource Q e o c y V z)
    (xr : IntrinsicSum Q x n r) (yt : IntrinsicSum Q y n t)
    (mr : am_mul Q e o m r U) (ht : am_mul Q e o h t V)
    (rm : ZRational Q e o m) (rh : ZRational Q e o h)
    (mm : am_mul Q e o m m R) (hh : am_mul Q e o h h S) : SameRow Q R S := by
  have grp := an_group w
  have pq := ro_rise w (ro_add w (ro_unit w).1 (ro_unit w).1 two)
    (ro_unit w) (an_swap w en)
  obtain ⟨rz,⟨Z,rZ,onZ⟩,test⟩ := bp_obstruction w kc lc hi hp pn two en curve nn qj
    (bg_source.mpr ⟨x,U,first⟩)
  obtain ⟨T,read,_⟩ := bp_read w kc lc hi hp pn two en rz
  obtain ⟨b,eb,tr⟩ := id read
  obtain ⟨_,bb,_⟩ := am_total w (az_diff_axis w am_unit (zr_axis w rz) eb) b
  have qd := (hj_trace w kc lc hi hp pn bb en).mp tr
  obtain ⟨v,zv⟩ := grp.reversible.toProbeSum.total z n
  have nv := ((bp_filter w kc lc hi hp pn two en curve nn qj rz rZ onZ zv read).mp (test T read)).1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,left⟩ := bg_rate w kc lc hi hp pn two en curve first xr mr zv
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,right⟩ := bg_rate w kc lc hi hp pn two en curve last yt ht zv
  obtain ⟨B,H,BB,bB,HH⟩ := left b T R eb read nv mm
  obtain ⟨C,G,CC,bC,GG⟩ := right b T S eb read nv hh
  exact bg_sign w pq bb qd BB CC bB bC HH GG ⟨m,rm,mm⟩ ⟨h,rh,hh⟩

/-- A third candidate determines a second anchor chord. The sum
    and product of the two distances coincide with the first pair. -/
theorem bg_only (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (curve : BSDCubic Q e o K L i p n c)
    (nn : am_mul Q e o n n j) (qj : am_mul Q e o q j k)
    (Wn : IntrinsicSum Q W n o)
    (pair : BGPair Q e o n c W k x U y V r t m R)
    (first : BGSource Q e o c x U z) (other : BGSource Q e o c u Y z) :
    SameRow Q u x ∨ SameRow Q u y := by
  obtain ⟨_,_,_,xr,yt,_,_,rt,rm,mm,mr,_,_,_,a,b,ea,eb,ab⟩ := pair
  obtain ⟨_,_,_,_,_,_,_,_,_,ur,vt,_,_,prod,rh,hh,hr,_,_,_,A,B,eA,eB,AB⟩ :=
    bg_anchor w kc lc hi hp pn two en curve nn qj Wn other.1 (bg_live w curve.1 other)
  have eq := bg_unique w kc lc hi hp pn two en curve nn qj first other xr ur mr hr rm rh mm hh
  have qa := defect_assoc w (an_swap w en) ea (an_swap w xr)
  have qb := defect_assoc w (an_swap w en) eb (an_swap w yt)
  have qA := defect_assoc w (an_swap w en) eA (an_swap w ur)
  have qB := defect_assoc w (an_swap w en) eB (an_swap w vt)
  have choice := bg_pairs w ab ((ag_rows w am_refl am_refl (am_rev eq)).mp AB) qa qb qA qB rt prod
  rcases choice with left|right
  · exact .inl ((an_group w).single ((ag_rows w am_refl left am_refl).mp eA) ea)
  exact .inr ((an_group w).single ((ag_rows w am_refl right am_refl).mp eA) eb)

#print axioms bg_unique
#print axioms bg_only
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
