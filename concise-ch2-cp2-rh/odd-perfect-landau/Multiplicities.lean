import Remainders

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- A single motion acts on both the unit and the current row. Its image
    lies immediately below the counting rows in the order by inclusion. -/
def CountMotion (Q : X → X → Prop) (e o p x y : X) : Prop :=
  ∃ A B, pmv_pair Q A B ∧ A e p ∧
    ImmediateRowImage Q (rc_count Q e o) (RowMoved Q (rc_count Q e o) A) ∧
    ∃ z, A x z ∧ SameRow Q z y

theorem count_motion_iff (w : rw_marked Q e o f M D P) :
    CountMotion Q e o p x y ↔ CountPrime Q e o p ∧ am_mul Q e o p x y := by
  constructor
  · rintro ⟨A,B,pair,ep,test,z,xz,zy⟩
    exact ⟨(count_prime_motion w).mpr ⟨A,B,pair,ep,test⟩,
      am_move w (am_of (am_exact w pair) ep xz) am_refl am_refl zy⟩
  rintro ⟨hp,px⟩
  obtain ⟨A,B,pair,ep,test⟩ := (count_prime_motion w).mp hp
  obtain ⟨z,xz⟩ := pair.1.1 x
  exact ⟨A,B,pair,ep,test,z,xz,am_congr w (am_of (am_exact w pair) ep xz) px am_refl am_refl⟩
variable {W : X → X → Prop}

/-- A rule assigning a count to each prime row. The agreement clause
    compares all representatives of a prime, including the given one. -/
def PrimeWeight (Q : X → X → Prop) (e o : X) (W : X → X → Prop) : Prop :=
  ∀ p, CountPrime Q e o p → ∃ k, rc_count Q e o k ∧ W p k ∧
    ∀ q l, CountPrime Q e o q → SameRow Q p q → W q l → SameRow Q k l

/-- Generate a product and a sum together. No ordering on factors and
    no uniqueness of the resulting value are built into the graph. -/
def PrimeTally (Q : X → X → Prop) (e o : X) (W : X → X → Prop) (x n : X) : Prop :=
  ∀ S : X → X → Prop, (∀ a j, SameRow Q a e → SameRow Q j o → S a j) →
    (∀ p a b j k l, CountMotion Q e o p a b → W p k → S a j → IntrinsicSum Q j k l → S b l) → S x n

theorem tally_start (xe : SameRow Q x e) (no : SameRow Q n o) :
    PrimeTally Q e o W x n := fun _ base _ => base x n xe no

theorem tally_push (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (pk : W p k) (t : PrimeTally Q e o W a j)
    (pa : am_mul Q e o p a b) (jk : IntrinsicSum Q j k l) :
    PrimeTally Q e o W b l :=
  fun S base step => step p a b j k l ((count_motion_iff w).mpr ⟨hp,pa⟩) pk (t S base step) jk

theorem tally_induct (w : rw_marked Q e o f M D P)
    (t : PrimeTally Q e o W x n) (S : X → X → Prop)
    (base : ∀ a j, SameRow Q a e → SameRow Q j o → S a j)
    (step : ∀ p a b j k l, CountPrime Q e o p → W p k → PrimeTally Q e o W a j →
      S a j → am_mul Q e o p a b → IntrinsicSum Q j k l → S b l) : S x n := by
  refine (t (fun a j => PrimeTally Q e o W a j ∧ S a j)
    (fun _ _ ae jo => ⟨tally_start ae jo,base _ _ ae jo⟩) ?_).2
  intro p a b j k l action pk h jk
  obtain ⟨hp,pa⟩ := (count_motion_iff w).mp action
  exact ⟨tally_push w hp pk h.1 pa jk,step p a b j k l hp pk h.1 h.2 pa jk⟩

theorem tally_move (w : rw_marked Q e o f M D P) (t : PrimeTally Q e o W x n)
    (xy : SameRow Q x y) (nm : SameRow Q n m) : PrimeTally Q e o W y m := by
  refine tally_induct w t (fun a j => ∀ b l, SameRow Q a b → SameRow Q j l →
    PrimeTally Q e o W b l) ?_ ?_ y m xy nm
  · exact fun _ _ ae jo _ _ ab jl =>
      tally_start (am_trans (am_rev ab) ae) (am_trans (am_rev jl) jo)
  intro p a b j k l hp pk h _ pa jk u v bu lv
  exact tally_push w hp pk h (am_move w pa am_refl am_refl bu)
    ((ag_rows w am_refl am_refl lv).mp jk)

theorem tally_input (w : rw_marked Q e o f M D P) (t : PrimeTally Q e o W x n) :
    rc_count Q e o x ∧ ¬ SameRow Q x o := by
  refine tally_induct w t (fun a _ => rc_count Q e o a ∧ ¬ SameRow Q a o) ?_ ?_
  · exact fun _ _ ae _ => ⟨count_move w (count_one w) (am_rev ae),
      fun ao => am_one_live w (am_trans (am_rev ae) ao)⟩
  exact fun _ _ _ _ _ _ hp _ _ h pa _ => ⟨count_mul w hp.1 h.1 pa,aq_live w pa hp.2.1 h.2⟩

theorem tally_output (w : rw_marked Q e o f M D P) (weight : PrimeWeight Q e o W)
    (t : PrimeTally Q e o W x n) : rc_count Q e o n := by
  refine tally_induct w t (fun _ j => rc_count Q e o j) (fun _ _ _ jo => rc_null jo) ?_
  intro p a b j k l hp pk _ hj _ jk
  obtain ⟨r,hr,_,unique⟩ := weight p hp
  exact count_add w hj (count_move w hr (unique p k hp am_refl pk)) jk

theorem tally_exists (w : rw_marked Q e o f M D P) (weight : PrimeWeight Q e o W)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o) : ∃ n, PrimeTally Q e o W x n := by
  refine count_prime_induction w hx nx (fun a => ∃ j, PrimeTally Q e o W a j) ?_ ?_
  · exact fun _ ae => ⟨o,tally_start ae am_refl⟩
  rintro p a b hp _ _ ⟨j,t⟩ pa
  obtain ⟨k,_,pk,_⟩ := weight p hp
  obtain ⟨l,jk⟩ := (an_group w).reversible.toProbeSum.total j k
  exact ⟨l,tally_push w hp pk t pa jk⟩

theorem tally_unit (w : rw_marked Q e o f M D P) (t : PrimeTally Q e o W x n)
    (xe : SameRow Q x e) : SameRow Q n o := by
  refine tally_induct w t (fun a j => SameRow Q a e → SameRow Q j o)
    (fun _ _ _ jo _ => jo) ?_ xe
  intro p a b j k l hp _ h _ pa _ be
  exact (hp.2.2.1 (factor_one w hp.1 (tally_input w h).1
    (am_move w pa am_refl am_refl be)).1).elim

/-- Remove a specified prime step even if it was taken earlier. In the
    second case the two motions commute on the remaining product. -/
theorem tally_strip (w : rw_marked Q e o f M D P) (weight : PrimeWeight Q e o W)
    (t : PrimeTally Q e o W x n) (hp : CountPrime Q e o p)
    (ha : rc_count Q e o a) (pa : am_mul Q e o p a x) :
    ∃ j k, PrimeTally Q e o W a j ∧ W p k ∧ IntrinsicSum Q j k n := by
  refine tally_induct w t (fun x n => ∀ a, rc_count Q e o a → am_mul Q e o p a x →
    ∃ j k, PrimeTally Q e o W a j ∧ W p k ∧ IntrinsicSum Q j k n) ?_ ?_ a ha pa
  · intro x n xe _ a ha pa
    exact (hp.2.2.1 (factor_one w hp.1 ha (am_move w pa am_refl am_refl xe)).1).elim
  intro q b x i u n hq qu tb ih qb iu a ha pa
  have hb := (tally_input w tb).1
  rcases count_euclid w hp hq.1 hb qb ⟨a,ha,pa⟩ with ⟨d,hd,pd⟩|⟨d,hd,pd⟩
  · have de := (hq.2.2.2 p d hp.1 hd pd).resolve_left hp.2.2.1
    have pq := am_congr w (am_one_right w (cd_axis w hp.1)) pd am_refl (am_rev de)
    have ba := (am_cancel w hp.2.1 (am_move w qb (am_rev pq) am_refl am_refl) pa).mpr am_refl
    obtain ⟨k,_,pk,agree⟩ := weight p hp
    exact ⟨i,k,tally_move w tb ba am_refl,pk,
      (ag_rows w am_refl (am_rev (agree q u hq pq qu)) am_refl).mp iu⟩
  obtain ⟨j,k,td,pk,jk⟩ := ih d hd pd
  obtain ⟨r,_,pq⟩ := cd_mul w hp.1 hq.1
  obtain ⟨s,_,qd⟩ := cd_mul w hq.1 hd
  obtain ⟨v,_,ps⟩ := cd_mul w hp.1 (count_mul w hq.1 hd qd)
  have rd := am_compose w (aq_comm w pq (cd_axis w hq.1)) pd qb
  have sa := (am_cancel w hp.2.1 ps pa).mpr (am_rev (am_assoc w pq qd rd ps))
  obtain ⟨l,ju⟩ := (an_group w).reversible.toProbeSum.total j u
  exact ⟨l,k,tally_push w hq qu td (am_move w qd am_refl am_refl sa) ju,pk,
    an_swap w (az_rotate w (an_swap w jk) ju iu)⟩

theorem tally_unique (w : rw_marked Q e o f M D P) (weight : PrimeWeight Q e o W)
    (t : PrimeTally Q e o W x n) (s : PrimeTally Q e o W x m) : SameRow Q n m := by
  refine tally_induct w t (fun a j => ∀ b, PrimeTally Q e o W a b → SameRow Q j b) ?_ ?_ m s
  · exact fun _ _ ae jo _ t' => am_trans jo (am_rev (tally_unit w t' ae))
  intro p a b j k l hp pk ta ih pa jk m tm
  obtain ⟨i,u,ti,pu,iu⟩ := tally_strip w weight tm hp (tally_input w ta).1 pa
  obtain ⟨_,_,_,agree⟩ := weight p hp
  have ku := am_trans (am_rev (agree p k hp am_refl pk)) (agree p u hp am_refl pu)
  exact (an_group w).single ((ag_rows w (ih i ti) ku am_refl).mp jk) iu

theorem tally_product (w : rw_marked Q e o f M D P)
    (tx : PrimeTally Q e o W x n) (ty : PrimeTally Q e o W y m)
    (xy : am_mul Q e o x y z) (nm : IntrinsicSum Q n m l) : PrimeTally Q e o W z l := by
  refine tally_induct w tx (fun a i => ∀ b j, am_mul Q e o a y b → IntrinsicSum Q i m j →
    PrimeTally Q e o W b j) ?_ ?_ z l xy nm
  · intro a i ae io b j ay im
    exact tally_move w ty (am_congr w am_one_left ay (am_rev ae) am_refl)
      ((rc_add_zero w io).mp (an_swap w im))
  intro p a b i k j hp pk ta ih pa ik z l by' jm
  obtain ⟨d,_,ay⟩ := cd_mul w (tally_input w ta).1 (tally_input w ty).1
  obtain ⟨r,im⟩ := (an_group w).reversible.toProbeSum.total i m
  obtain ⟨s,pd,_⟩ := am_total w (ad_axis w pa) d
  exact tally_push w hp pk (ih d r ay im)
    (am_move w pd am_refl am_refl (am_rev (am_assoc w pa ay by' pd)))
    (an_swap w (az_rotate w (an_swap w ik) im jm))

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Register one exactly when the motion sends the unit to the tested
    row. Agreement of names is never required. -/
def PrimeHit (Q : X → X → Prop) (e o q p k : X) : Prop :=
  (SameRow Q p q ∧ SameRow Q k e) ∨ ((¬ SameRow Q p q) ∧ SameRow Q k o)

def CountMultiplicity (Q : X → X → Prop) (e o q x n : X) : Prop :=
  PrimeTally Q e o (PrimeHit Q e o q) x n

theorem hit_weight (w : rw_marked Q e o f M D P) (q : X) :
    PrimeWeight Q e o (PrimeHit Q e o q) := by
  intro p _
  rcases hs_row_cases w p q with pq|np
  · refine ⟨e,count_one w,.inl ⟨pq,am_refl⟩,?_⟩
    rintro r l _ pr (⟨_,le⟩|⟨no,_⟩)
    · exact am_rev le
    exact (no (am_trans (am_rev pr) pq)).elim
  refine ⟨o,rc_null am_refl,.inr ⟨np,am_refl⟩,?_⟩
  rintro r l _ pr (⟨rq,_⟩|⟨_,lo⟩)
  · exact (np (am_trans pr rq)).elim
  exact am_rev lo
variable {F G : X → X → Prop}

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- The support of the simultaneous record is exactly the set of prime
    divisors. One direction removes a prescribed step, the other locates
    a step whose image of the unit agrees with the tested row. -/
theorem multiplicity_support (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (t : CountMultiplicity Q e o p x n) :
    CountDvd Q e o p x ↔ ¬ SameRow Q n o := by
  constructor
  · rintro ⟨a,ha,pa⟩ no
    obtain ⟨j,k,tj,hit,jk⟩ := tally_strip w (hit_weight w p) t hp ha pa
    have ke := (hit.resolve_right (fun bad => bad.1 am_refl)).2
    exact roc_live w (tally_output w (hit_weight w p) tj)
      ((ag_rows w am_refl ke am_refl).mp jk) no
  refine tally_induct w t (fun a j => (¬ SameRow Q j o) → CountDvd Q e o p a) ?_ ?_
  · exact fun _ _ _ jo nj => (nj jo).elim
  intro q a b j k l hq hit ta ih qa jk nl
  have ha := (tally_input w ta).1
  rcases hit with ⟨qp,_⟩|⟨_,ko⟩
  · exact ⟨a,ha,am_move w qa qp am_refl am_refl⟩
  have jl := (rc_add_zero w ko).mp jk
  exact cd_trans w (ih (fun jo => nl (am_trans (am_rev jl) jo)))
    ⟨q,hq.1,aq_comm w qa (cd_axis w ha)⟩

def MultiplicityOrder (Q : X → X → Prop) (e o x y : X) : Prop :=
  ∀ p j k, CountPrime Q e o p → CountMultiplicity Q e o p x j →
    CountMultiplicity Q e o p y k → Within Q e o j k

theorem multiplicity_forward (w : rw_marked Q e o f M D P)
    (d : CountDvd Q e o x y) : MultiplicityOrder Q e o x y := by
  obtain ⟨a,ha,xa⟩ := d
  intro p j k _ tj tk
  have na := fun ao => (tally_input w tk).2 ((am_zero w xa).mpr (.inr ao))
  obtain ⟨l,tl⟩ := tally_exists w (hit_weight w p) ha na
  obtain ⟨r,jl⟩ := (an_group w).reversible.toProbeSum.total j l
  have rk := tally_unique w (hit_weight w p) (tally_product w tj tl xa jl) tk
  exact ⟨l,tally_output w (hit_weight w p) tl,(ag_rows w am_refl am_refl rk).mp jl⟩

theorem multiplicity_cancel (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (pa : am_mul Q e o p a x)
    (pb : am_mul Q e o p b y) (xy : MultiplicityOrder Q e o x y) :
    MultiplicityOrder Q e o a b := by
  intro q n m hq tn tm
  obtain ⟨k,_,hit,_⟩ := hit_weight w q p hp
  have g := an_group w
  obtain ⟨i,nk⟩ := g.reversible.toProbeSum.total n k
  obtain ⟨j,mk⟩ := g.reversible.toProbeSum.total m k
  obtain ⟨d,hd,id'⟩ := xy q i j hq (tally_push w hp hit tn pa nk) (tally_push w hp hit tm pb mk)
  obtain ⟨r,nd⟩ := g.reversible.toProbeSum.total n d
  have rm := g.cancel (az_rotate w (an_swap w nk) nd id') (an_swap w mk) am_refl
  exact ⟨d,hd,(ag_rows w am_refl am_refl rm).mp nd⟩

/-- Compare two endpoints by every prime coordinate. Positivity excludes
    zero, where the product paths do not start or end. -/
theorem multiplicity_order (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (hy : rc_count Q e o y) (ny : ¬ SameRow Q y o) :
    CountDvd Q e o x y ↔ MultiplicityOrder Q e o x y := by
  refine ⟨multiplicity_forward w,?_⟩
  refine count_prime_induction w hx nx (fun a => ∀ b, rc_count Q e o b →
    (¬ SameRow Q b o) → MultiplicityOrder Q e o a b → CountDvd Q e o a b) ?_ ?_ y hy ny
  · exact fun _ ae _ hb _ _ => ⟨_,hb,am_move w am_one_left (am_rev ae) am_refl am_refl⟩
  intro p a x hp ha na ih pa y hy ny order
  have live := aq_live w pa hp.2.1 na
  obtain ⟨n,tn⟩ := tally_exists w (hit_weight w p) (count_mul w hp.1 ha pa) live
  obtain ⟨m,tm⟩ := tally_exists w (hit_weight w p) hy ny
  have nn := (multiplicity_support w hp tn).mp ⟨a,ha,pa⟩
  obtain ⟨d,hd,nd⟩ := order p n m hp tn tm
  have nm : ¬ SameRow Q m o := by
    intro mo
    exact nn (ro_proper w (roc_nonnegative w (tally_output w (hit_weight w p) tn))
      (roc_nonnegative w hd) ((ag_rows w am_refl am_refl mo).mp nd)).1
  obtain ⟨b,hb,pb⟩ := (multiplicity_support w hp tm).mpr nm
  have nb := fun bo => ny ((am_zero w pb).mpr (.inr bo))
  obtain ⟨r,hr,ar⟩ := ih b hb nb (multiplicity_cancel w hp pa pb order)
  exact ⟨r,hr,am_compose w pa ar pb⟩
variable {F G : X → X → Prop}

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- A repeated factor supplies its exponent at every name of the prime
    and zero at every other row. -/
theorem multiplicity_power (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (pk : rpow_at Q e o p k d) (q : X) :
    (SameRow Q p q → CountMultiplicity Q e o q d k) ∧
    ((¬ SameRow Q p q) → CountMultiplicity Q e o q d o) := by
  refine pk.2 (fun j a => (SameRow Q p q → CountMultiplicity Q e o q a j) ∧
    ((¬ SameRow Q p q) → CountMultiplicity Q e o q a o)) ?_ ?_
  · exact fun _ _ jo ae => ⟨fun _ => tally_start ae jo,fun _ => tally_start ae am_refl⟩
  intro j l a b ih jl pa
  have oo := ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1
  exact ⟨fun pq => tally_push w hp (.inl ⟨pq,am_refl⟩) (ih.1 pq) pa jl,
    fun np => tally_push w hp (.inr ⟨np,am_refl⟩) (ih.2 np) pa oo⟩

theorem multiplicity_move (w : rw_marked Q e o f M D P)
    (tx : CountMultiplicity Q e o p x n) (pq : SameRow Q p q) :
    CountMultiplicity Q e o q x n := by
  refine tally_induct w tx (CountMultiplicity Q e o q) (fun _ _ => tally_start) ?_
  intro a b c i u v ha hit _ ih ab iu
  have h : PrimeHit Q e o q a u := by
    rcases hit with ⟨ap,ue⟩|⟨nap,uo⟩
    · exact .inl ⟨am_trans ap pq,ue⟩
    exact .inr ⟨fun aq => nap (am_trans aq (am_rev pq)),uo⟩
  exact tally_push w ha h ih ab iu

theorem multiplicity_power_test (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (tx : CountMultiplicity Q e o p x n) (pk : rpow_at Q e o p k d) :
    CountDvd Q e o d x ↔ Within Q e o k n := by
  have td := (multiplicity_power w hp pk p).1 am_refl
  obtain ⟨hd,nd⟩ := tally_input w td
  obtain ⟨hx,nx⟩ := tally_input w tx
  refine ⟨fun div => multiplicity_forward w div p k n hp td tx,?_⟩
  intro kn
  apply (multiplicity_order w hd nd hx nx).mpr
  intro q j l hq tj tl
  have agree : ∀ r s, CountMultiplicity Q e o q d r → CountMultiplicity Q e o q d s →
      SameRow Q r s := fun _ _ => tally_unique w (hit_weight w q)
  rcases hs_row_cases w p q with pq|np
  · have kj := agree k j ((multiplicity_power w hp pk q).1 pq) tj
    have nl := tally_unique w (hit_weight w q) (multiplicity_move w tx pq) tl
    obtain ⟨a,ha,ka⟩ := kn
    exact ⟨a,ha,(ag_rows w kj am_refl nl).mp ka⟩
  have oj := agree o j ((multiplicity_power w hp pk q).2 np) tj
  exact ⟨l,tally_output w (hit_weight w q) tl,
    (ag_rows w oj am_refl am_refl).mp (((an_group w).reversible.toProbeSum.zero (ra_origin w) l).1)⟩

theorem count_bound_antisymm (w : rw_marked Q e o f M D P)
    (xy : Within Q e o x y) (yx : Within Q e o y x) : SameRow Q x y := by
  obtain ⟨a,ha,xa⟩ := xy
  obtain ⟨b,hb,yb⟩ := yx
  have g := an_group w
  obtain ⟨t,ab⟩ := g.reversible.toProbeSum.total a b
  have to' := g.cancel (az_rotate w xa ab yb) (g.reversible.toProbeSum.zero (ra_origin w) x).2 am_refl
  have ao := (ro_proper w (roc_nonnegative w ha) (roc_nonnegative w hb)
    ((ag_rows w am_refl am_refl to').mp ab)).1
  exact (rc_add_zero w ao).mp xa

/-- Characterize the same number by the entire divisibility test against
    powers of the prime. The maximum must be attained. -/
def GreatestPower (Q : X → X → Prop) (e o p x n : X) : Prop :=
  (∃ d, rpow_at Q e o p n d ∧ CountDvd Q e o d x) ∧
    ∀ k a, rpow_at Q e o p k a → CountDvd Q e o a x → Within Q e o k n

theorem multiplicity_greatest (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (t : CountMultiplicity Q e o p x n) :
    GreatestPower Q e o p x n := by
  obtain ⟨d,_,pn,_⟩ := rpow_total w (cd_axis w hp.1) (tally_output w (hit_weight w p) t)
  exact ⟨⟨d,pn,(multiplicity_power_test w hp t pn).mpr
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩⟩,
    fun _ _ pk => (multiplicity_power_test w hp t pk).mp⟩

end

#print axioms CountMotion
#print axioms count_motion_iff
#print axioms PrimeWeight
#print axioms PrimeTally
#print axioms tally_start
#print axioms tally_push
#print axioms tally_induct
#print axioms tally_move
#print axioms tally_input
#print axioms tally_output
#print axioms tally_exists
#print axioms tally_unit
#print axioms tally_strip
#print axioms tally_unique
#print axioms tally_product
#print axioms PrimeHit
#print axioms CountMultiplicity
#print axioms hit_weight
#print axioms multiplicity_support
#print axioms MultiplicityOrder
#print axioms multiplicity_forward
#print axioms multiplicity_cancel
#print axioms multiplicity_order
#print axioms multiplicity_power
#print axioms multiplicity_move
#print axioms multiplicity_power_test
#print axioms count_bound_antisymm
#print axioms GreatestPower
#print axioms multiplicity_greatest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
