import OPGeometric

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

/-- Multiplying a power reading by the predecessor of its prime can
    insert a spurious prime. If that predecessor supplies q, division
    of the reading by q is decided by the number of terms. -/
theorem op_power_hit (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hq : CountPrime Q e o q)
    (pow : rpow_at Q e o p k a) (power : DivisorRead Q e o a h b)
    (pa : am_mul Q e o p a z) (ke : IntrinsicSum Q k e j) :
    (CongruentCount Q e o q z e ↔ CongruentCount Q e o q p e ∨ CountDvd Q e o q b) ∧
    (CongruentCount Q e o q p e → (CountDvd Q e o q b ↔ CountDvd Q e o q j)) := by
  obtain ⟨m,hm,me⟩ := (rc_cases hp.1).resolve_left hp.2.1
  have hb := (count_read_counts w power.2).2.2
  obtain ⟨u,hu,mb⟩ := cd_mul w hm hb
  have ue := op_geometric w hp pow power me pa mb
  have shift : ∀ x y, rc_count Q e o x → IntrinsicSum Q x e y →
      (CongruentCount Q e o q y e ↔ CountDvd Q e o q x) := by
    intro x y hx xe
    refine ⟨fun ye => residue_gap_dvd w hq.1 hx (an_swap w xe) (residue_symm ye),?_⟩
    rintro ⟨v,hv,qv⟩
    exact residue_symm (residue_add_multiple w (count_one w) hq.1 hq.2.1 hv qv (an_swap w xe))
  have pm := shift m p hm me
  have zu := shift u z hu ue
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro ze
    rcases count_euclid w hq hm hb mb (zu.mp ze) with qm|qb
    · exact .inl (pm.mpr qm)
    exact .inr qb
  · intro either
    apply zu.mpr
    rcases either with pe|qb
    · exact cd_trans w (pm.mp pe) ⟨b,hb,mb⟩
    exact cd_trans w qb ⟨m,hm,aq_comm w mb (cd_axis w hb)⟩
  intro pe
  have bj := op_power_residue w hp pow power hq.1 hq.2.1 pe ke
  exact ⟨residue_dvd_transport w hq.1 bj,residue_dvd_transport w hq.1 (residue_symm bj)⟩

/-- When an even exponent k contributes q, the next power
    returns to one modulo q. Multiplying again exhibits p as the
    square of p^(k/2+1) in the same comparison. -/
theorem op_even_hit (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hp : CountPrime Q e o p) (hq : CountPrime Q e o q)
    (pow : rpow_at Q e o p k a) (power : DivisorRead Q e o a h b)
    (dk : CountDvd Q e o d k) (qb : CountDvd Q e o q b) :
    ∃ y r, rc_count Q e o y ∧ am_mul Q e o y y r ∧ CongruentCount Q e o q r p := by
  obtain ⟨i,hi,di⟩ := dk
  have ii := ad_right w (an_group w) two am_one_left am_one_left di
  obtain ⟨t,_,pt,_⟩ := rpow_total w (cd_axis w hp.1) hi
  have ht := (tally_input w ((multiplicity_power w hp pt p).1 am_refl)).1
  obtain ⟨v,_,tv⟩ := cd_mul w ht ht
  have va := rpow_congr w (rpow_add w pt pt ii tv) pow am_refl am_refl
  have tt := am_move w tv am_refl am_refl va
  obtain ⟨y,hy,py⟩ := cd_mul w hp.1 ht
  obtain ⟨z,hz,pa⟩ := cd_mul w hp.1 (count_read_counts w power.2).1
  obtain ⟨r,_,pr⟩ := cd_mul w hp.1 hz
  have yt := am_compose w py tt pa
  have yy := am_compose w py (aq_comm w yt (cd_axis w ht)) pr
  obtain ⟨j,ke⟩ := (an_group w).reversible.toProbeSum.total k e
  have ze := (op_power_hit w hp hq pow power pa ke).1.mpr (.inr qb)
  exact ⟨y,r,hy,yy,residue_mul_right w hq.1 hq.2.1 ze hp.1 (aq_comm w pr (cd_axis w hz)) am_one_left⟩

#print axioms op_power_hit
#print axioms op_even_hit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
