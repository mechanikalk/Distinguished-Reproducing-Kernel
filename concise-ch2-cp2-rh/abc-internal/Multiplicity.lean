import CountImages

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.InternalAbc
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}
variable {W : X → X → Prop}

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
variable {F G : X → X → Prop}

/-- Register one exactly when the motion sends the unit to the tested
    row. Agreement of names is never required. -/
def PrimeHit (Q : X → X → Prop) (e o q p k : X) : Prop :=
  (SameRow Q p q ∧ SameRow Q k e) ∨ ((¬ SameRow Q p q) ∧ SameRow Q k o)

def CountMultiplicity (Q : X → X → Prop) (e o q x n : X) : Prop :=
  PrimeTally Q e o (PrimeHit Q e o q) x n

def CountLength (Q : X → X → Prop) (e o x n : X) : Prop :=
  PrimeTally Q e o (fun _ k => SameRow Q k e) x n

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

theorem length_weight (w : rw_marked Q e o f M D P) :
    PrimeWeight Q e o (fun _ k => SameRow Q k e) :=
  fun _ _ => ⟨e,count_one w,am_refl,fun _ _ _ _ le => am_rev le⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}
variable {F G : X → X → Prop}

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

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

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

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g i j k l m n p q r s t u v x y z : X}

def CountCoprime (Q : X → X → Prop) (e o a d : X) : Prop :=
  ∀ c, rc_count Q e o c → CountDvd Q e o c a → CountDvd Q e o c d → SameRow Q c e

/-- The two multiples differ by g. The disjunction records the sign,
    keeping both coefficients in the counting rows. -/
def CountBezout (Q : X → X → Prop) (e o a d g : X) : Prop :=
  ∃ x y s t, rc_count Q e o x ∧ rc_count Q e o y ∧
    am_mul Q e o a x s ∧ am_mul Q e o d y t ∧
    (IntrinsicSum Q s g t ∨ IntrinsicSum Q t g s)

theorem bezout_translate (w : rw_marked Q e o f M D P)
    (sg : IntrinsicSum Q s g t) (us : IntrinsicSum Q u s v) (ut : IntrinsicSum Q u t z) :
    IntrinsicSum Q v g z :=
  an_swap w (az_rotate w (an_swap w sg) (an_swap w us) (an_swap w ut))

/-- If m = n q + r, add n q y to both multiples n x and r y.
    They become n (q y + x) and m y with the same gap. -/
theorem bezout_step (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (hn : rc_count Q e o n) (hq : rc_count Q e o q)
    (nq : am_mul Q e o n q p) (pr : IntrinsicSum Q p r m)
    (prev : CountBezout Q e o n r g) : CountBezout Q e o m n g := by
  obtain ⟨x,y,s,t,hx,hy,nx,ry,gap⟩ := prev
  obtain ⟨d,hd,qy⟩ := cd_mul w hq hy
  obtain ⟨u,_,nd⟩ := cd_mul w hn hd
  obtain ⟨i,dx⟩ := (an_group w).reversible.toProbeSum.total d x
  have hi := count_add w hd hx dx
  obtain ⟨j,_,ni⟩ := cd_mul w hn hi
  obtain ⟨z,_,my⟩ := cd_mul w hm hy
  have us := ag_distrib w dx nd nx ni
  have ut := ad_right w (an_group w) pr (am_compose w nq qy nd) ry my
  refine ⟨y,i,z,j,hy,hi,my,ni,?_⟩
  rcases gap with sg|tg
  · exact .inr (bezout_translate w sg us ut)
  exact .inl (bezout_translate w tg ut us)

/-- The Euclidean descent preserves the common divisors. Lifting its
    terminal equality back through every division gives coefficients. -/
theorem count_bezout (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hd : rc_count Q e o d)
    (gcd : CountGCD Q e o a d g) : CountBezout Q e o a d g := by
  let Goal (n : X) := ∀ m, rc_count Q e o m → CountDvd Q e o g m → CountDvd Q e o g n →
    (∀ c, rc_count Q e o c → CountDvd Q e o c m → CountDvd Q e o c n → CountDvd Q e o c g) →
      CountBezout Q e o m n g
  refine row_count_descent w Goal ?_ hd a ha gcd.2.1 gcd.2.2.1 (fun _ => count_greatest w gcd)
  intro n hn ih m hm gm gn greatest
  rcases hs_row_cases w n o with no|nn
  · have mg := cd_antisymm w (greatest m hm (cd_self w hm) (cd_zero w hm no)) gm
    exact ⟨e,o,g,o,count_one w,rc_null am_refl,
      am_move w (am_one_right w (cd_axis w hm)) am_refl am_refl mg,
      am_zero_right w (cd_axis w hn),.inr ((an_group w).reversible.toProbeSum.zero (ra_origin w) g).1⟩
  obtain ⟨q,p,r,b,hq,nq,pr,hr,hb,rb,nb⟩ := count_remainder w hm hn nn
  have np : CountDvd Q e o n p := ⟨q,hq,nq⟩
  have gr := cd_diff w gcd.1 hr (cd_trans w gn np) gm pr
  apply bezout_step w hm hn hq nq pr
  apply ih r hr ⟨b,hb,nb,rb⟩ n hn gn gr
  exact fun c hc cn cr => greatest c hc (cd_add w (cd_trans w cn np) cr pr) cn

theorem count_coprime_bezout (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hd : rc_count Q e o d) :
    CountCoprime Q e o a d ↔ CountBezout Q e o a d e := by
  constructor
  · intro cop
    obtain ⟨g,gcd⟩ := count_gcd w ha hd
    have ge := cop g gcd.1 gcd.2.1 gcd.2.2.1
    obtain ⟨x,y,s,t,hx,hy,ax,dy,gap⟩ := count_bezout w ha hd gcd
    refine ⟨x,y,s,t,hx,hy,ax,dy,?_⟩
    rcases gap with sg|tg
    · exact .inl ((ag_rows w am_refl ge am_refl).mp sg)
    exact .inr ((ag_rows w am_refl ge am_refl).mp tg)
  rintro ⟨x,y,s,t,hx,hy,ax,dy,gap⟩ c hc ca cd
  have cs := cd_trans w ca ⟨x,hx,ax⟩
  have ct := cd_trans w cd ⟨y,hy,dy⟩
  have ce : CountDvd Q e o c e := by
    rcases gap with se|te
    · exact cd_diff w hc (count_one w) cs ct se
    exact cd_diff w hc (count_one w) ct cs te
  obtain ⟨k,hk,ck⟩ := ce
  exact (factor_one w hc hk ck).1

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b m n p t x y : X}

/-- If t = m k is also a multiple of n, the scaled gcd of m and n
    shows that n divides k whenever the gcd is the unit. -/
theorem crt_product_dvd (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (hn : rc_count Q e o n)
    (mn : am_mul Q e o m n p) (cop : CountCoprime Q e o m n)
    (mt : CountDvd Q e o m t) (nt : CountDvd Q e o n t) : CountDvd Q e o p t := by
  obtain ⟨g,hg,gm,gn,gen⟩ := count_gcd w hm hn
  obtain ⟨k,hk,mk⟩ := mt
  obtain ⟨u,_,nk⟩ := cd_mul w hn hk
  have kg := am_move w (am_one_right w (cd_axis w hk)) am_refl (am_rev (cop g hg gm gn)) am_refl
  obtain ⟨l,hl,nl⟩ := gen n k t u k hn hk (aq_comm w mk (cd_axis w hk))
    (aq_comm w nk (cd_axis w hk)) kg nt ⟨k,hk,nk⟩
  exact ⟨l,hl,am_compose w mn nl mk⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d h j k m n p r s t u v x y z : X}
variable {T U : X → Prop}

/-- A counting quotient of a nonzero target is positive. Its predecessor
    times d supplies the gap, so scanning through n omits no divisor. -/
theorem divisor_within (w : rw_marked Q e o f M D P) (hd : rc_count Q e o d)
    (nn : ¬ SameRow Q n o) (dn : CountDvd Q e o d n) : Within Q e o d n := by
  obtain ⟨k,hk,dk⟩ := dn
  obtain ⟨a,ha,ak⟩ := (rc_cases hk).resolve_left
    (fun ko => nn ((am_zero w dk).mpr (.inr ko)))
  obtain ⟨b,hb,da⟩ := cd_mul w hd ha
  exact ⟨b,hb,an_swap w (ag_distrib w ak da (am_one_right w (cd_axis w hd)) dk)⟩

theorem read_no_back (w : rw_marked Q e o f M D P)
    (ab : Smaller Q e o a b) (ba : Within Q e o b a) : False := by
  obtain ⟨u,hu,nu,au⟩ := ab
  obtain ⟨v,hv,bv⟩ := ba
  have g := an_group w
  obtain ⟨z,uv⟩ := g.reversible.toProbeSum.total u v
  have zo := g.cancel (az_rotate w au uv bv) (g.reversible.toProbeSum.zero (ra_origin w) a).2 am_refl
  exact nu (ro_proper w (roc_nonnegative w hu) (roc_nonnegative w hv)
    ((ag_rows w am_refl am_refl zo).mp uv)).1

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
#print axioms CountLength
#print axioms hit_weight
#print axioms length_weight
#print axioms multiplicity_support
#print axioms MultiplicityOrder
#print axioms multiplicity_forward
#print axioms multiplicity_cancel
#print axioms multiplicity_order
#print axioms count_bound_antisymm
#print axioms CountCoprime
#print axioms CountBezout
#print axioms bezout_translate
#print axioms bezout_step
#print axioms count_bezout
#print axioms count_coprime_bezout
#print axioms crt_product_dvd
#print axioms divisor_within
#print axioms read_no_back

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.InternalAbc
