import OPDoubleBandBound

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

/-- Recover an actual prime norm above n and through twice n from
    any nonunit result of this one comparison. -/
theorem op_double_band_hit (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e g)
    (hn : rc_count Q e o n) (dn : Within Q e o d n) (dz : am_mul Q e o d n z)
    (test : OPDoubleBand Q e o d n y) (hit : ¬ SameRow Q y e) :
    ∃ x c s, rc_count Q e o x ∧ CountDvd Q e o d x ∧ Smaller Q e o n x ∧
      Within Q e o x z ∧ am_mul Q e o x x c ∧ IntrinsicSum Q c e s ∧ CountPrime Q e o s ∧
      CountDvd Q e o s y := by
  obtain ⟨a,m,u,v,h,nn,ae,prod,proj,hh,he,gcd⟩ := test
  have hd := rc_succ (count_one w) two
  have ho : rc_count Q e o o := rc_null am_refl
  have zero : IntrinsicSum Q o z z := an_swap w ((rc_add_zero w am_refl).mpr am_refl)
  have ny : ¬ SameRow Q y o := by
    obtain ⟨q,_,yq⟩ := gcd.2.2.1
    exact fun yo => (op_batch_live w hd ho prod).2.2 ((am_zero w yq).mpr (.inl yo))
  obtain ⟨p,hp,py⟩ := count_prime_factor w gcd.1 ny hit
  have zm := op_double_band_range w hn dn nn ae dz
  obtain ⟨mp,pu⟩ := (op_batch_extract w hd ho prod dz zero zm proj hh he gcd hp).mp py
  obtain ⟨j,k,x,c,s,band,dj,ok,xx,ce,ps⟩ := op_batch_hit w hd ho prod hp pu
  have kx := (rc_add_zero w am_refl).mp (an_swap w ok)
  have dx := am_move w dj am_refl am_refl kx
  have hx := count_mul w hd band.1 dx
  have nx := aq_live w dx (roc_live w (count_one w) two) band.2.1
  have even : CountDvd Q e o d x := ⟨j,band.1,dx⟩
  have xz := op_within_mul w hd band.2.2 dx dz
  have xm := within_trans w xz zm
  obtain ⟨q,_,gm⟩ := cd_mul w (rc_succ (rc_succ (rc_succ hd three) four) five)
    (op_projector_live w proj).1
  have sq := op_double_band_bound w two three four five hn nn ae dz hx xz xx ce gm
  have miss := (op_projector_nonzero w proj hx nx xm xx ce).mpr ⟨p,hp,mp,ps⟩
  have ve := (op_projector_fifth w two three four five proj hx nx even xm xx ce gm sq).mp miss
  obtain ⟨ms,cover⟩ := (op_projector_unit w proj hx nx xm xx ce).mp ve
  have hc := count_mul w hx hx xx
  exact ⟨x,c,s,hx,even,(op_double_band_order w hn nn ae hx nx xx ce).mp ms,xz,xx,ce,
    (count_image_prime w (rc_succ hc ce) (roc_live w hc ce)).mpr cover,
    (op_batch_unit w hd ho prod proj hh he gcd band dj ok nx xm xx ce).mpr ⟨ms,cover⟩⟩

#print axioms op_double_band_hit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
