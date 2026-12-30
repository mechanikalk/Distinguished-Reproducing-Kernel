import BPoRelative
import BPoMoving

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

theorem bpo_regular (w : rw_marked Q e o f M D P)
    (nb : ¬ SameRow Q B o) (mask : BUMask Q e o o B h) : ¬ SameRow Q h o := by
  obtain ⟨n,q,j,k,c,b,g,y,u,l,r,two,en,nn,⟨_,qq,qv⟩,⟨_,_,ad⟩,bb,jc,kb,gy,uu,ql,nr⟩ := mask
  have hn := ri_two_live w two
  have hq := (count_prime_three w two (an_swap w en)).2.1
  have nk := aq_live w qv hq (aq_live w qq hq hq)
  have ny := aq_live w kb nk (aq_live w bb nb nb)
  have go' := (am_zero w jc).mpr (.inr ((am_zero w ad).mpr (.inl am_refl)))
  have nu := fun uo => ny (am_trans ((rc_add_zero w go').mp (an_swap w gy)) uo)
  exact aq_live w nr hn (aq_live w ql hq (aq_live w uu nu nu))

/-- At each recovered turn keep the original prime, cubic and position
    obtained by contact at the unit. That position itself is free. -/
def BPoEight (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (i : X) : Prop :=
  ∃ n p c j z t y h, IntrinsicSum Q e e n ∧ CountPrime Q e o n ∧
    IntrinsicSum Q e i p ∧ PrimeEquation Q e o i p ∧ NormAt Q e o p n ∧
    hs_cube Q e o n c ∧ BSDCubic Q e o K L i p n c ∧
    am_mul Q e o n n j ∧ IntrinsicSum Q z n t ∧ am_mul Q e o j t e ∧
    BUPoint Q e o o c z y ∧ BPoAt Q e o n n z ∧
    BUFree Q e o o c (fun _ => False) z ∧ BUIndependent Q e o o c e ∧
    BUMask Q e o o c h ∧ ¬ SameRow Q h o ∧
    (∀ i d, rpow_at Q e o j i d → BPoRatio Q e o o c n z d) ∧
    ∀ s G, BORepeat Q e o (BUCoeff Q e o o c h) s G →
      BCnSample Q e o (BUCoeff Q e o o c h) G s ∧
      (¬ SameRow Q s o → (BOFades Q e o (BUCoeff Q e o o c h) s ↔
        BPoMoving Q e o o c n z G))

theorem bpo_eight (w : rw_marked Q e o f M D P)
    (base : BPResult Q e o K L) (hi : Turn Q e o i) : BPoEight Q e o K L i := by
  obtain ⟨n,p,q,c,j,k,W,two,prime,ei,hp,pn,_,cube,curve,_,nn,_,_,_,_,_,_,_,_,_,_,
    z,t,y,rz,ry,⟨r,v,z3,yy,rc⟩,_,zn,jt,_⟩ := base.2 i hi
  have zero : Whole Q e o o := .inl (rc_null am_refl)
  have hc := bp_whole_cube w (.inl prime.1) cube
  obtain ⟨h,mask⟩ := (bu_mask w zero hc).1
  obtain ⟨_,nn',nj⟩ := id cube
  have nh := bpo_regular w (aq_live w nj prime.2.1 (aq_live w nn' prime.2.1 prime.2.1)) mask
  have pt : BUPoint Q e o o c z y := ⟨rz,ry,r,o,r,v,v,z3,am_zero_left,
    (rc_add_zero w am_refl).mpr am_refl,rc,yy,(rc_add_zero w am_refl).mpr am_refl⟩
  obtain ⟨a,jz,_⟩ := am_total w (ad_axis w jt) z
  obtain ⟨b,jn,_⟩ := am_total w (ad_axis w jt) n
  have ab := ag_distrib w zn jz jn jt
  have hn : Whole Q e o n := .inl prime.1
  have hj := whole_mul w hn hn nn
  have ha := bpo_diff w (.inl (count_one w)) (whole_mul w hj hn jn) ab
  have eb : BPEven Q e o n b := ⟨j,hj,aq_comm w jn (cd_axis w prime.1)⟩
  obtain ⟨u,nz,_⟩ := am_total w (cd_axis w prime.1) z
  have test : BPoAt Q e o n n z :=
    ⟨u,n,a,nz,hn,bhc_assoc w nn nz jz,ha,fun ea => bp_odd_one w prime (bp_even_add w ea eb ab)⟩
  have hit : BPoFamily Q e o o c n n z := ⟨⟨y,pt⟩,test⟩
  have free := bpo_free w two prime zero hc hn ⟨e,.inl (count_one w),am_one_right w (cd_axis w prime.1)⟩ hit
  exact ⟨n,p,c,j,z,t,y,h,two,prime,ei,hp,pn,cube,curve,nn,zn,jt,pt,test,free,
    bpo_one w two prime zero hc ⟨z,hit⟩,mask,nh,
    fun _ _ => bpo_ratio w two prime nn zero hc hit,
    fun _ _ path => ⟨bpo_sample w two prime zero hc mask nh path ⟨z,hit⟩,
      fun ns => bpo_moving w two prime zero hc mask nh path ns hit⟩⟩

#print axioms bpo_regular
#print axioms BPoEight
#print axioms bpo_eight
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
