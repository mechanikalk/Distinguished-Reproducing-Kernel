import AbcOccurrenceCost
import AbcOccurrenceCover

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

/-- The construction below takes the product of the positive
    multiplicities. Only divisibility by each one and its cost matter. -/
def AbcOccurrenceBudget (Q : X → X → Prop) (e o n k D' : X) : Prop :=
  ∃ r l u t x y z, AbcRadical Q e o n r ∧ CountLength Q e o r l ∧
    rc_count Q e o u ∧ am_mul Q e o r u n ∧
    rc_count Q e o t ∧ (¬ SameRow Q t o) ∧ AbcOccurrenceCover Q e o n t ∧
    rpow_at Q e o t k x ∧ rpow_at Q e o D' l y ∧ am_mul Q e o y u z ∧ Within Q e o x z

variable {D' : X}

/-- A fresh prime block p^(i+1) restores one p to the radical.
    Its other i copies pay for the kth power of i+1, up to k^k. -/
theorem abc_occurrence_block (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) (kk : rpow_at Q e o k k D')
    (hp : CountPrime Q e o p) (hi : rc_count Q e o i) (ij : IntrinsicSum Q i e j)
    (pi' : rpow_at Q e o p i x) (px : am_mul Q e o p x y)
    (hz : rc_count Q e o z) (nz : ¬ SameRow Q z o)
    (yz : am_mul Q e o y z n) (fresh : ¬ CountDvd Q e o p z)
    (old : AbcOccurrenceBudget Q e o z k D') : AbcOccurrenceBudget Q e o n k D' := by
  obtain ⟨s,l,u,t,A,B,C,rad,len,hu,su,ht,nt,cover,tk,Dl,Bu,AC⟩ := old
  have hj := rc_succ hi ij
  have hx := abc_power_count w hp.1 pi'
  have hD := abc_power_count w hk kk
  obtain ⟨r,_,ps⟩ := cd_mul w hp.1 rad.1
  obtain ⟨L,lL⟩ := (an_group w).reversible.toProbeSum.total l e
  obtain ⟨U,hU,xu⟩ := cd_mul w hx hu
  obtain ⟨T,hT,jt⟩ := cd_mul w hj ht
  have nj := roc_live w hi ij
  obtain ⟨P,jk,hP,_⟩ := abc_power w hj nj hk
  obtain ⟨X',_,PA⟩ := cd_mul w hP (abc_power_count w ht tk)
  obtain ⟨Y,hY,DB⟩ := cd_mul w hD (abc_power_count w hD Dl)
  obtain ⟨Z,_,YU⟩ := cd_mul w hY hU
  obtain ⟨R,_,Dx⟩ := cd_mul w hD hx
  have PR := abc_occurrence_cost w hk nk hp hi ij jk kk pi' Dx
  have RC := aq_quad w DB xu Dx Bu YU
  exact ⟨r,L,U,T,X',Y,Z,abc_occurrence_radical w hp hi pi' px hz nz yz fresh rad ps,
    tally_push w hp am_refl len ps lL,hU,aq_quad w px su ps xu yz,hT,aq_live w jt nj nt,
    abc_occurrence_cover w hp hi ij pi' px hz nz yz fresh ht cover jt,
    (rpow_product w jt jk tk).mpr PA,rpow_succ Dl lL DB,YU,
    abc_mul_mono w hP (count_mul w (abc_power_count w hD Dl) hu Bu) PR AC PA RC⟩

theorem abc_occurrence_product (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) (kk : rpow_at Q e o k k D')
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) : AbcOccurrenceBudget Q e o n k D' := by
  refine row_count_descent w
    (fun b => (¬ SameRow Q b o) → AbcOccurrenceBudget Q e o b k D') ?_ hn nn
  intro b hb ih nb
  rcases hs_row_cases w b e with be|ne
  · have ek : rpow_at Q e o e k e :=
      hk (fun i => rpow_at Q e o e i e)
        (fun _ io => rpow_null am_unit io am_refl)
        (fun _ _ prev step => rpow_succ prev step am_one_left)
    have miss : ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p b := by
      rintro p hp ⟨a,ha,pa⟩
      exact hp.2.2.1 (factor_one w hp.1 ha (am_move w pa am_refl am_refl be)).1
    have rad : AbcRadical Q e o b e :=
      ⟨count_one w,fun t ht => ⟨fun _ p h np test pb =>
        (miss p ((count_image_prime w h np).mpr test) pb).elim,fun _ => ⟨t,ht,am_one_left⟩⟩⟩
    exact ⟨e,o,e,e,e,e,e,rad,tally_start am_refl am_refl,count_one w,
      am_move w am_one_left am_refl am_refl (am_rev be),count_one w,am_one_live w,
      fun p _ hp pb _ => (miss p hp pb).elim,ek,
      rpow_null (cd_axis w (abc_power_count w hk kk)) am_refl am_refl,am_one_left,abc_within_self w e⟩
  obtain ⟨p,hp,pb⟩ := count_prime_factor w hb nb ne
  obtain ⟨i,j,x,y,z,hi,ij,_,pi',px,hz,nz,yz,fresh,zb⟩ := abc_occurrence_strip w hb nb hp pb
  exact abc_occurrence_block w hk nk kk hp hi ij pi' px hz nz yz fresh (ih z hz zb nz)

/-- One constant controls simultaneous multiples of all positive
    multiplicities, with no upper bound on any multiplicity. -/
theorem abc_occurrence_uniform (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) :
    ∃ H, rc_count Q e o H ∧ (¬ SameRow Q H o) ∧
      ∀ n, rc_count Q e o n → (¬ SameRow Q n o) →
        ∃ t x y, rc_count Q e o t ∧ (¬ SameRow Q t o) ∧ AbcOccurrenceCover Q e o n t ∧
          rpow_at Q e o t k x ∧ am_mul Q e o H n y ∧ Within Q e o x y := by
  obtain ⟨D',kk,hD,_⟩ := abc_power w hk nk hk
  obtain ⟨H,hH,nH,all⟩ := abc_distinct_bound w hD
  refine ⟨H,hH,nH,?_⟩
  intro n hn nn
  obtain ⟨r,l,u,t,x,y,z,rad,len,hu,ru,ht,nt,cover,tk,Dl,yu,xz⟩ :=
    abc_occurrence_product w hk nk kk hn nn
  obtain ⟨s,_,Hr⟩ := cd_mul w hH rad.1
  obtain ⟨Y,_,Hn⟩ := cd_mul w hH hn
  have ys := all n r l y s hn nn rad len Dl Hr
  exact ⟨t,x,Y,ht,nt,cover,tk,Hn,within_trans w xz
    (abc_mul_mono w (abc_power_count w hD Dl) hu ys (abc_within_self w u) yu
      (am_compose w Hr ru Hn))⟩

#print axioms AbcOccurrenceBudget
#print axioms abc_occurrence_block
#print axioms abc_occurrence_product
#print axioms abc_occurrence_uniform
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
