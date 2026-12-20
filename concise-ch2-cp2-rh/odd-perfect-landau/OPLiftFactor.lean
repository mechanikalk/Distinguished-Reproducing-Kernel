import OPFivePowers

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

/-- The two surviving terms of N(x + ph) are p² and (ph)².
    The first comes from p + p·x², since x² + 1 = p. -/
theorem op_lift_factor (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hh : rc_count Q e o h) (dbl : IntrinsicSum Q h h x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e p)
    (pd : IntrinsicSum Q p d g) (pp : am_mul Q e o p p q)
    (gh : am_mul Q e o g h z) (zz : am_mul Q e o z z c)
    (ce : IntrinsicSum Q c e s) (h2 : am_mul Q e o h h i)
    (ie : IntrinsicSum Q i e b) : am_mul Q e o q b s := by
  have law := an_group w
  have hx := count_add w hh hh dbl
  have ha := count_mul w hx hx xx
  have hp := rc_succ ha ae
  have hq := count_mul w hp hp pp
  have hi := count_mul w hh hh h2
  obtain ⟨j,u,r,m,pa,pj,ph,rr,um⟩ := op_lift_expand w two hp pd hh dbl gh xx ae zz ce
  obtain ⟨n,_,qn⟩ := cd_mul w hq hi
  have nm := am_congr w (aq_quad w pp h2 ph ph qn) rr am_refl am_refl
  have qi := am_move w qn am_refl am_refl nm
  have jp := ag_distrib w ae pa (am_one_right w (cd_axis w hp)) pp
  have qm := (ag_rows w (law.single pj (an_swap w jp)) am_refl am_refl).mp um
  obtain ⟨v,_,qb⟩ := cd_mul w hq (rc_succ hi ie)
  have mq := ag_distrib w ie qi (am_one_right w (cd_axis w hq)) qb
  exact am_move w qb am_refl am_refl (law.single mq (an_swap w qm))

/-- Four copies of N(h) equal p + 3. A common divisor must
    divide three, which cannot divide the turn reading p. -/
theorem op_lift_coprime (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hh : rc_count Q e o h) (dbl : IntrinsicSum Q h h x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e p)
    (h2 : am_mul Q e o h h i) (ie : IntrinsicSum Q i e b) :
    CountCoprime Q e o p b := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨t,three⟩ := plus d e
  obtain ⟨l,four⟩ := plus t e
  have ht := count_prime_three w two three
  have hl := rc_succ ht.1 four
  have hi := count_mul w hh hh h2
  have hb := rc_succ hi ie
  have dh := (ri_double w two).mpr dbl
  obtain ⟨v,_,li⟩ := cd_mul w hl hi
  have xv := aq_quad w (op_four w two three four) h2 dh dh li
  have la := am_move w li am_refl am_refl (am_congr w xv xx am_refl am_refl)
  obtain ⟨u,_,lb⟩ := cd_mul w hl hb
  have al := ag_distrib w ie la (am_one_right w (cd_axis w hl)) lb
  have pt := bezout_translate w (an_swap w four) ae al
  intro r hr rp rb
  have ru := cd_trans w rb (show CountDvd Q e o b u from ⟨l,hl,aq_comm w lb (cd_axis w hb)⟩)
  obtain ⟨k,hk,rk⟩ := cd_diff w hr ht.1 rp ru pt
  rcases ht.2.2.2 r k hr hk rk with re|ke
  · exact re
  have tr := am_congr w rk (am_one_right w (cd_axis w hr)) am_refl ke
  have tp := cd_move w rp (am_rev tr) am_refl
  exact (op_no_turn w two three four ht.1 hl four (cd_self w hl)
    ⟨x,a,p,count_add w hh hh dbl,xx,ae,tp⟩).elim

/-- Every prime of p appears in the lift exactly twice as often as
    in p itself. This holds even when p has several prime factors. -/
theorem op_lift_tally (w : rw_marked Q e o f M D P)
    (hb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (cop : CountCoprime Q e o p b) (pp : am_mul Q e o p p q)
    (qb : am_mul Q e o q b s) (hr : CountPrime Q e o r) (rp : CountDvd Q e o r p) :
    (¬ CountDvd Q e o r b) ∧ ∀ k j, CountMultiplicity Q e o r p k →
      IntrinsicSum Q k k j → CountMultiplicity Q e o r s j := by
  have free : ¬ CountDvd Q e o r b := fun rb => hr.2.2.1 (cop r hr.1 rp rb)
  refine ⟨free,?_⟩
  intro k j tk kk
  obtain ⟨l,tl⟩ := tally_exists w (hit_weight w r) hb nb
  have lo := (hs_row_cases w l o).resolve_right
    (fun nl => free ((multiplicity_support w hr tl).mpr nl))
  exact tally_product w (tally_product w tk tk pp kk) tl qb ((rc_add_zero w lo).mpr am_refl)

/-- The lift splits into coprime factors p² and N(h). If p is
    prime, its multiplicity in N(z) is exactly two. -/
theorem op_lift_complete (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hh : rc_count Q e o h) (dbl : IntrinsicSum Q h h x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e p)
    (pd : IntrinsicSum Q p d g) (pp : am_mul Q e o p p q)
    (gh : am_mul Q e o g h z) (zz : am_mul Q e o z z c)
    (ce : IntrinsicSum Q c e s) (h2 : am_mul Q e o h h i)
    (ie : IntrinsicSum Q i e b) :
    am_mul Q e o q b s ∧ CountCoprime Q e o p b ∧ CountCoprime Q e o q b ∧
      (∀ r, CountPrime Q e o r → CountDvd Q e o r p →
        (¬ CountDvd Q e o r b) ∧ ∀ k j, CountMultiplicity Q e o r p k →
          IntrinsicSum Q k k j → CountMultiplicity Q e o r s j) ∧
      (CountPrime Q e o p → CountMultiplicity Q e o p s d) := by
  have qb := op_lift_factor w two hh dbl xx ae pd pp gh zz ce h2 ie
  have cop := op_lift_coprime w two hh dbl xx ae h2 ie
  have hx := count_add w hh hh dbl
  have hp := rc_succ (count_mul w hx hx xx) ae
  have hi := count_mul w hh hh h2
  have nb := roc_live w hi ie
  have exactHit := fun r (hr : CountPrime Q e o r) (rp : CountDvd Q e o r p) =>
    op_lift_tally w (rc_succ hi ie) nb cop pp qb hr rp
  refine ⟨qb,cop,?_,exactHit,?_⟩
  · intro u hu uq ub
    apply (hs_row_cases w u e).resolve_right
    intro ne
    have nu : ¬ SameRow Q u o := by
      intro uo
      obtain ⟨v,_,uv⟩ := ub
      exact nb ((am_zero w uv).mpr (.inl uo))
    obtain ⟨r,hr,ru⟩ := count_prime_factor w hu nu ne
    have rp := (count_euclid w hr hp hp pp (cd_trans w ru uq)).elim (fun h => h) (fun h => h)
    exact (exactHit r hr rp).1 (cd_trans w ru ub)
  intro prime
  have one := (multiplicity_power w prime (rpow_one w (cd_axis w hp)) p).1 am_refl
  exact (exactHit p prime (cd_self w hp)).2 e d one two

#print axioms op_lift_factor
#print axioms op_lift_coprime
#print axioms op_lift_tally
#print axioms op_lift_complete
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
