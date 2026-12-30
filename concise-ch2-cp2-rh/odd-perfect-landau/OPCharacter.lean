import OPExchange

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

/-- In the reverse direction a square complement has odd divisor
    sum. Multiplying it by the power reading preserves the class of
    two modulo four, independent of perfection. -/
theorem op_shape_return (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (hp : CountPrime Q e o p) (pe : CongruentCount Q e o l p e)
    (ke : CongruentCount Q e o l k e) (pow : rpow_at Q e o p k a)
    (am : am_mul Q e o a m n) (free : ¬ CountDvd Q e o p m)
    (hy : rc_count Q e o y) (yy : am_mul Q e o y y m) :
    CountDvd Q e o d s ∧ ¬ CountDvd Q e o l s := by
  have hd := rc_succ (count_one w) two
  have nd := roc_live w (count_one w) two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have nl := roc_live w ht four
  have dd := op_four w two three four
  obtain ⟨ha,na⟩ := tally_input w ((multiplicity_power w hp pow p).1 am_refl)
  have nm : ¬ SameRow Q m o := fun mo => read.1 ((am_zero w am).mpr (.inr mo))
  have hm := count_mul w hy hy yy
  have om : ¬ CountDvd Q e o d m := fun dm =>
    odd (cd_trans w dm ⟨a,ha,aq_comm w am (cd_axis w hm)⟩)
  obtain ⟨h,b,power,_⟩ := divisor_read_exists w ha na
  obtain ⟨j,u,base,_,hu,_⟩ := divisor_read_exists w hm nm
  have bu := (op_chain_product w hp pow free am power base read).2
  obtain ⟨g,kg⟩ := (an_group w).reversible.toProbeSum.total k e
  have bd := residue_trans w hl (op_power_residue w hp pow power hl nl pe kg)
    (residue_add_right w hl nl ke (count_one w) kg two)
  obtain ⟨v,_,du⟩ := cd_mul w hd hu
  have sv := residue_mul_right w hl nl bd hu bu du
  have ou := (op_square_read w two base om).mpr ⟨y,hy,yy⟩
  have ed : Smaller Q e o e d := ⟨e,count_one w,am_one_live w,two⟩
  obtain ⟨x,r,hx,dx,re⟩ := (count_class_quotient w hd nd (count_one w) ed).mp
    (op_odd w two hu ou)
  obtain ⟨z,dr,_⟩ := am_total w (cd_axis w hd) r
  have lx := am_compose w dd dx dr
  have zd := ag_distrib w re dr (am_one_right w (cd_axis w hd)) du
  have vd := residue_symm (residue_add_multiple w hd hl nl hx lx (an_swap w zd))
  have sd := residue_trans w hl sv vd
  have small : Smaller Q e o d l := ⟨d,hd,nd,az_rotate w three two four⟩
  have sd' := crt_restrict w hd nd ⟨d,hd,dd⟩ sd
  exact ⟨residue_dvd_transport w hd (residue_symm sd') (cd_self w hd),
    fun ls => fixed_small_nonmultiple w hl nl hd nd small (residue_dvd_transport w hl sd ls)⟩

/-- For an odd perfect number the total supplies the single factor
    of two. The full chain then satisfies the complementary equations. -/
theorem op_special (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) :
    ∃ p k a m y h b j u r v, CountPrime Q e o p ∧ CountMultiplicity Q e o p n k ∧
      (¬ CountDvd Q e o d k) ∧ CongruentCount Q e o l p e ∧ CongruentCount Q e o l k e ∧
      TurnRoot Q e o p ∧ rpow_at Q e o p k a ∧ am_mul Q e o a m n ∧
      (¬ CountDvd Q e o p m) ∧ rc_count Q e o y ∧ am_mul Q e o y y m ∧
      DivisorRead Q e o a h b ∧ DivisorRead Q e o m j u ∧
      rc_count Q e o r ∧ rc_count Q e o v ∧ am_mul Q e o d r b ∧
      am_mul Q e o a v u ∧ am_mul Q e o r v m ∧
      ∀ q i, CountPrime Q e o q → CountMultiplicity Q e o q n i →
        ((¬ CountDvd Q e o d i) ↔ SameRow Q q p) := by
  have hn := (count_read_counts w read.2).1
  have hd := rc_succ (count_one w) two
  obtain ⟨z,_,dz⟩ := cd_mul w hd hn
  have zs := (an_group w).single (ad_right w (an_group w) two am_one_left am_one_left dz) perfect
  have dn := am_move w dz am_refl am_refl zs
  have once : ¬ CountDvd Q e o l s := fun ls => odd
    (op_unscale w (roc_live w (count_one w) two) hd (op_four w two three four) dn ls)
  obtain ⟨p,k,a,m,y,h,b,j,u,r,hp,tk,ok,pe,ke,root,pow,am,free,hy,yy,power,base,hr,dr,unique⟩ :=
    op_shape w two three four read odd ⟨n,hn,dn⟩ once
  obtain ⟨v,hv,av,rv⟩ := (op_exchange w two hp pow am free power base read hr dr).mp perfect
  exact ⟨p,k,a,m,y,h,b,j,u,r,v,hp,tk,ok,pe,ke,root,pow,am,free,hy,yy,power,base,
    hr,hv,dr,av,rv,unique⟩

#print axioms op_shape_return
#print axioms op_special
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
