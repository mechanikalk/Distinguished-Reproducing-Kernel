import OPCloseStep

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

/-- To reach u from a, choose a multiple of the step congruent to
    u + la. Adding a gives u + pa when p = l + 1. -/
theorem op_close_index (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hl : rc_count Q e o l) (le : IntrinsicSum Q l e p)
    (hs : rc_count Q e o s) (miss : ¬ CountDvd Q e o p s)
    (hu : rc_count Q e o u) (ha : rc_count Q e o a) :
    ∃ i v z, rc_count Q e o i ∧ am_mul Q e o i s v ∧ IntrinsicSum Q a v z ∧
      CongruentCount Q e o p z u := by
  have cop : CountCoprime Q e o s p := by
    rintro d hd ds ⟨q,hq,dq⟩
    rcases hp.2.2.2 d q hd hq dq with de|qe
    · exact de
    have dp := am_congr w (am_one_right w (cd_axis w hd)) dq am_refl (am_rev qe)
    exact (miss (cd_move w ds dp am_refl)).elim
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨x,hx,la⟩ := cd_mul w hl ha
  obtain ⟨y,_,pa⟩ := cd_mul w hp.1 ha
  obtain ⟨r,ux⟩ := plus u x
  obtain ⟨t,uy⟩ := plus u y
  have ra := bezout_translate w (ad_right w (an_group w) le la am_one_left pa) ux uy
  obtain ⟨v,_,vr,i,hi,si⟩ := crt_term w hp.1 hs hp.2.1 cop (count_add w hu hx ux)
  obtain ⟨z,va⟩ := plus v a
  exact ⟨i,v,z,hi,aq_comm w si (cd_axis w hi),an_swap w va,
    residue_trans w hp.1 (residue_add_right w hp.1 hp.2.1 vr ha va ra)
      (residue_symm (residue_add_multiple w hu hp.1 hp.2.1 ha pa uy))⟩

/-- Five consecutive readings at a step prime to five cover every
    target class. Only agreement of the successive sums is required. -/
theorem op_close_cover {F : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (hs : rc_count Q e o s) (miss : ¬ CountDvd Q e o F s) (hu : rc_count Q e o u)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) (hc : rc_count Q e o c)
    (hg : rc_count Q e o g) (hh : rc_count Q e o h)
    (ab : ∃ z, IntrinsicSum Q a s z ∧ CongruentCount Q e o F z b)
    (bc : ∃ z, IntrinsicSum Q b s z ∧ CongruentCount Q e o F z c)
    (cg : ∃ z, IntrinsicSum Q c s z ∧ CongruentCount Q e o F z g)
    (gh : ∃ z, IntrinsicSum Q g s z ∧ CongruentCount Q e o F z h) :
    CongruentCount Q e o F a u ∨ CongruentCount Q e o F b u ∨
    CongruentCount Q e o F c u ∨ CongruentCount Q e o F g u ∨
    CongruentCount Q e o F h u := by
  have prime := op_five_prime w two three four five
  have hF := prime.1
  have nF := prime.2.1
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  obtain ⟨i,v,z,hi,iv,av,zu⟩ := op_close_index w prime hl five hs miss hu ha
  let position := fun j y => rc_count Q e o y ∧ ∃ x r,
    am_mul Q e o j s x ∧ IntrinsicSum Q a x r ∧ CongruentCount Q e o F r y
  have first : position o a := ⟨ha,o,a,am_zero_left,
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) a).2,residue_refl w ha hF nF⟩
  have step : ∀ {j k x y}, position j x → IntrinsicSum Q j e k → rc_count Q e o k →
      rc_count Q e o y → (∃ r, IntrinsicSum Q x s r ∧ CongruentCount Q e o F r y) →
      position k y := by
    rintro j k x y ⟨_,m,n,jm,am,nx⟩ jk hk hy ⟨r,xs,ry⟩
    obtain ⟨q,_,ks⟩ := cd_mul w hk hs
    obtain ⟨b',aq⟩ := (an_group w).reversible.toProbeSum.total a q
    have ns := bezout_translate w (ad_right w (an_group w) jk jm am_one_left ks) am aq
    exact ⟨hy,q,b',ks,aq,residue_trans w hF (residue_add_right w hF nF nx hs ns xs) ry⟩
  have hit : ∀ {j y}, position j y → CongruentCount Q e o F i j →
      CongruentCount Q e o F y u := by
    rintro j y ⟨_,m,n,jm,am,ny⟩ ij
    have vm := residue_mul_right w hF nF ij hs iv jm
    have zn := residue_add_right w hF nF vm ha (an_swap w av) (an_swap w am)
    exact residue_trans w hF (residue_symm (residue_trans w hF zn ny)) zu
  have second := step first ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
    (count_one w) hb ab
  have third := step second two hd hc bc
  have fourth := step third three ht hg cg
  have fifth := step fourth four hl hh gh
  rcases op_five_residue w two three four five hi with ⟨k,hk,fk⟩|ie|id'|it|il
  · have oi := residue_add_multiple w (rc_null am_refl) hF nF hk fk
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) i).1
    exact .inl (hit first (residue_symm oi))
  · exact .inr (.inl (hit second ie))
  · exact .inr (.inr (.inl (hit third id')))
  · exact .inr (.inr (.inr (.inl (hit fourth it))))
  exact .inr (.inr (.inr (.inr (hit fifth il))))

#print axioms op_close_index
#print axioms op_close_cover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
