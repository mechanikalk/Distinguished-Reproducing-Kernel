import BPAll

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


variable {g h A B R S U V W Z : X}

/-- Both identities, the actual third point, and the whole intersection
    on the recovered axis. The abscissas may coincide. -/
def BPThird (Q : X → X → Prop) (e o n c m d x y z : X) : Prop :=
  (∃ l u, IntrinsicSum Q x y l ∧ IntrinsicSum Q l z u ∧ am_mul Q e o m m u) ∧
  (∀ r s t l k, IntrinsicSum Q x n r → IntrinsicSum Q y n s → IntrinsicSum Q z n t →
    am_mul Q e o r s l → (am_mul Q e o l t k ↔ am_mul Q e o d d k)) ∧
  (∃ v, ZRational Q e o v ∧ BPLineAt Q e o n m d z v ∧ FibrePoint Q e o c z v) ∧
  ∀ W, Aligned Q e W →
    (BPCut Q e o n c m d W ↔ SameRow Q W x ∨ SameRow Q W y ∨ SameRow Q W z)

theorem bp_third_unique (w : rw_marked Q e o f M D P)
    (first : BPThird Q e o n c m d x y z) (second : BPThird Q e o n c m d x y Z) :
    SameRow Q z Z := by
  obtain ⟨_,_,xy,lz,mm⟩ := first.1
  obtain ⟨_,_,xy',lz',mm'⟩ := second.1
  exact (an_group w).cancel ((ag_rows w ((an_group w).single xy xy') am_refl am_refl).mp lz)
    lz' (am_congr w mm mm' am_refl am_refl)

/-- Once the residual test is met, rationality and the two line
    identities are forced. Nothing is divided by the first distance. -/
theorem bp_third (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (curve : BSDCubic Q e o K L i p n c)
    (rm : ZRational Q e o m) (rd : ZRational Q e o d)
    (rx : ZRational Q e o x) (ry : ZRational Q e o y)
    (mm : am_mul Q e o m m u) (md : am_mul Q e o m d v) (vv : IntrinsicSum Q v v j)
    (dd : am_mul Q e o d d k) (ea : IntrinsicSum Q e a x) (eb : IntrinsicSum Q e b y)
    (left : BPColumn Q e o q u j a r A) (qb : IntrinsicSum Q q b s)
    (ab : IntrinsicSum Q a b h) (ht : IntrinsicSum Q h t u)
    (hit : am_mul Q e o r A k) (st : am_mul Q e o s t A) :
    ∃ z, ZRational Q e o z ∧ BPThird Q e o n c m d x y z := by
  have grp := an_group w
  have one := zr_whole w (.inl (count_one w))
  have rn := zr_add w one one two
  have rq := zr_add w one rn en
  have ru := zr_mul w rm rm mm
  have rv := zr_mul w rm rd md
  have rj := zr_axis w (zr_add w rv rv vv)
  have rh := zr_add w (zr_sub w rx one ea) (zr_sub w ry one eb) ab
  have rt := zr_sub w ru rh ht
  obtain ⟨z,nz⟩ := grp.reversible.onto n t
  have rz := zr_sub w rt rn nz
  obtain ⟨g,eg⟩ := grp.reversible.onto e z
  have qg := defect_assoc w (an_swap w en) eg nz
  obtain ⟨_,_,_,_,qa,_⟩ := id left
  have xr := an_swap w (az_rotate w (an_swap w en) ea qa)
  have ys := an_swap w (az_rotate w (an_swap w en) eb qb)
  have all : ∀ W, Aligned Q e W →
      (BPCut Q e o n c m d W ↔ SameRow Q W x ∨ SameRow Q W y ∨ SameRow Q W z) := by
    intro W rw
    obtain ⟨f',ef⟩ := grp.reversible.onto e W
    have rf := az_diff_axis w am_unit rw ef
    obtain ⟨V,rV,qf,_⟩ := ah_sum w (zr_axis w rq) rf
    obtain ⟨B,_,right⟩ := bp_column w (zr_axis w rq) (zr_axis w ru) rj rf qf
    refine (bp_cut w kc lc hi hp pn two en curve mm md vv dd ef right).trans
      ((bp_all w left right ab ht qb qg rV (zr_axis w rt) hit st).trans ⟨?_,?_⟩)
    · rintro (fa|fb|fg)
      · exact .inl (grp.single ((ag_rows w am_refl fa am_refl).mp ef) ea)
      · exact .inr (.inl (grp.single ((ag_rows w am_refl fb am_refl).mp ef) eb))
      exact .inr (.inr (grp.single ((ag_rows w am_refl fg am_refl).mp ef) eg))
    rintro (wx|wy|wz)
    · exact .inl (grp.cancel ef ea wx)
    · exact .inr (.inl (grp.cancel ef eb wy))
    exact .inr (.inr (grp.cancel ef eg wz))
  obtain ⟨l,xy,lz⟩ := bp_total w two ea eb (an_swap w nz) ab ht
  obtain ⟨Y,line,pt⟩ := (all z (zr_axis w rz)).mpr (.inr (.inr am_refl))
  refine ⟨z,rz,⟨l,u,xy,lz,mm⟩,?_,⟨Y,bp_rational_line w rn rm rd rz line,line,pt⟩,all⟩
  intro R S T L' K' xR yS zT RS
  have rs := am_move w RS (grp.single xR xr) (grp.single yS ys) am_refl
  have target := am_move w (am_compose w rs st hit) am_refl
    (grp.single (an_swap w nz) zT) am_refl
  exact ⟨fun mul => am_move w dd am_refl am_refl (am_congr w target mul am_refl am_refl),
    fun mul => am_move w target am_refl am_refl (am_congr w dd mul am_refl am_refl)⟩

#print axioms BPThird
#print axioms bp_third_unique
#print axioms bp_third
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
