import CountDivisorRead
import CountInverse

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d h j k m n p r s t u v x y z : X}

/-- Test whether multiplication by x can reach the unit modulo n. -/
def UnitResidue (Q : X → X → Prop) (e o n x : X) : Prop :=
  ∃ y, CountInverse Q e o n x y

/-- From the unit through n, count the rows passing the inverse test.
    The second reading of the same traversal is left unobserved. -/
def CountTotient (Q : X → X → Prop) (e o n t : X) : Prop :=
  (¬ SameRow Q n o) ∧ ∃ s, CountRead Q e o (UnitResidue Q e o n) n t s

theorem unit_residue_decide (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (hx : rc_count Q e o x) :
    UnitResidue Q e o n x ∨ ¬ UnitResidue Q e o n x := by
  obtain ⟨d,gcd⟩ := count_gcd w hx hn
  rcases hs_row_cases w d e with de|nd
  · left
    apply (count_inverse_iff w hx hn nn).mp
    intro c hc cx cn
    obtain ⟨k,hk,ck⟩ := count_greatest w gcd hc cx cn
    exact (factor_one w hc hk (am_move w ck am_refl am_refl de)).1
  exact .inr (fun inv => nd ((count_inverse_iff w hx hn nn).mpr inv d gcd.1 gcd.2.1 gcd.2.2.1))

theorem unit_residue_move (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (hx : rc_count Q e o x) (nm : SameRow Q n m) (xy : SameRow Q x y)
    (hit : UnitResidue Q e o n x) : UnitResidue Q e o m y := by
  have cop := (count_inverse_iff w hx hn nn).mpr hit
  apply (count_inverse_iff w (count_move w hx xy) (count_move w hn nm)
    (fun mo => nn (am_trans nm mo))).mp
  intro d hd dy dm
  exact cop d hd (cd_move w dy am_refl (am_rev xy)) (cd_move w dm am_refl (am_rev nm))

theorem totient_unique (w : rw_marked Q e o f M D P)
    (left : CountTotient Q e o n t) (right : CountTotient Q e o m u)
    (nm : SameRow Q n m) : SameRow Q t u := by
  obtain ⟨nn,s,first⟩ := left
  obtain ⟨nz,v,second⟩ := right
  have hn := (count_read_counts w first).1
  have hm := (count_read_counts w second).1
  have move : ∀ x y, rc_count Q e o x → rc_count Q e o y → SameRow Q x y →
      (UnitResidue Q e o n x ↔ UnitResidue Q e o m y) :=
    fun _ _ hx hy xy => ⟨unit_residue_move w hn nn hx nm xy,
      unit_residue_move w hm nz hy (am_rev nm) (am_rev xy)⟩
  exact (count_read_unique w move first second nm).1

theorem totient_exists (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) :
    ∃ t, CountTotient Q e o n t ∧ rc_count Q e o t ∧
      ∀ m u, SameRow Q n m → CountTotient Q e o m u → SameRow Q t u := by
  obtain ⟨t,s,read⟩ := count_read_exists w (T := UnitResidue Q e o n)
    (fun _ hx => unit_residue_decide w hn nn hx) hn
  have phi : CountTotient Q e o n t := ⟨nn,s,read⟩
  exact ⟨t,phi,(count_read_counts w read).2.1,fun _ _ nm other => totient_unique w phi other nm⟩

/-- A common divisor other than the unit would be p itself, too large
    to divide any positive count strictly below p. -/
theorem unit_residue_prime (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o) (xp : Smaller Q e o x p) :
    UnitResidue Q e o p x := by
  apply (count_inverse_iff w hx hp.1 hp.2.1).mp
  rintro d hd dx ⟨k,hk,dk⟩
  rcases hp.2.2.2 d k hd hk dk with de|ke
  · exact de
  have dp := am_congr w (am_one_right w (cd_axis w hd)) dk am_refl (am_rev ke)
  exact (read_no_back w xp (divisor_within w hp.1 nx (cd_move w dx dp am_refl))).elim

/-- At every earlier endpoint the first reading advances at every step. -/
theorem totient_prime_prefix (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hn : rc_count Q e o n) (np : Smaller Q e o n p) :
    ∃ s, CountRead Q e o (UnitResidue Q e o p) n n s := by
  refine rc_induct hn (fun x => Smaller Q e o x p →
    ∃ s, CountRead Q e o (UnitResidue Q e o p) x x s) ?_ ?_ np
  · exact fun _ xo _ => ⟨o,count_read_start xo xo am_refl⟩
  intro a b ha ih ab bp
  obtain ⟨s,old⟩ := ih (read_smaller_back w ab bp)
  obtain ⟨t,sb⟩ := (an_group w).reversible.toProbeSum.total s b
  have hit := unit_residue_prime w hp (rc_succ ha ab) (roc_live w ha ab) bp
  exact ⟨t,count_read_next ha old ab (.inl ⟨hit,ab,sb⟩)⟩

theorem totient_prime (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (read : CountTotient Q e o p t) : IntrinsicSum Q t e p := by
  obtain ⟨a,ha,ap⟩ := (rc_cases hp.1).resolve_left hp.2.1
  obtain ⟨s,old⟩ := totient_prime_prefix w hp ha ⟨e,count_one w,am_one_live w,ap⟩
  have miss : ¬ UnitResidue Q e o p p := fun hit =>
    hp.2.2.1 ((count_inverse_iff w hp.1 hp.1 hp.2.1).mpr hit p hp.1
      (cd_self w hp.1) (cd_self w hp.1))
  have full : CountTotient Q e o p a :=
    ⟨hp.2.1,s,count_read_next ha old ap (.inr ⟨miss,am_refl,am_refl⟩)⟩
  exact (ag_rows w (totient_unique w full read am_refl) am_refl am_refl).mp ap

/-- At modulus one the single tested row is a divisor and a unit residue. -/
theorem readings_unit (w : rw_marked Q e o f M D P) :
    DivisorRead Q e o e e e ∧ CountTotient Q e o e e := by
  have one := count_one w
  have zero := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  have start (T : X → Prop) : CountRead Q e o T o o o :=
    count_read_start am_refl am_refl am_refl
  have hit : UnitResidue Q e o e e :=
    ⟨e,one,e,am_one_left,residue_refl w one one (am_one_live w)⟩
  exact ⟨⟨am_one_live w,count_read_next (rc_null am_refl) (start _) zero
      (.inl ⟨cd_self w one,zero,zero⟩)⟩,
    am_one_live w,e,count_read_next (rc_null am_refl) (start _) zero (.inl ⟨hit,zero,zero⟩)⟩

def CountReadings (Q : X → X → Prop) (e o : X) : Prop :=
  DivisorRead Q e o e e e ∧ CountTotient Q e o e e ∧
  (∀ n, rc_count Q e o n → (¬ SameRow Q n o) →
    (∀ d, rc_count Q e o d → CountDvd Q e o d n → Within Q e o d n) ∧
    (∃ c s, DivisorRead Q e o n c s ∧ rc_count Q e o c ∧ rc_count Q e o s ∧
      ∀ m k v, SameRow Q n m → DivisorRead Q e o m k v → SameRow Q c k ∧ SameRow Q s v) ∧
    ∃ t, CountTotient Q e o n t ∧ rc_count Q e o t ∧
      ∀ m u, SameRow Q n m → CountTotient Q e o m u → SameRow Q t u) ∧
  ∀ p, CountPrime Q e o p →
    (∀ x, rc_count Q e o x → (¬ SameRow Q x o) → Smaller Q e o x p → UnitResidue Q e o p x) ∧
    (∀ c s, DivisorRead Q e o p c s → IntrinsicSum Q e e c ∧ IntrinsicSum Q p e s) ∧
    ∀ t, CountTotient Q e o p t → IntrinsicSum Q t e p

theorem count_readings (w : rw_marked Q e o f M D P) : CountReadings Q e o := by
  obtain ⟨div,phi⟩ := readings_unit w
  exact ⟨div,phi,fun _ hn nn => ⟨fun _ hd => divisor_within w hd nn,
      divisor_read_exists w hn nn,totient_exists w hn nn⟩,
    fun _ hp => ⟨fun _ => unit_residue_prime w hp,fun _ _ => divisor_prime w hp,
      fun _ => totient_prime w hp⟩⟩

#print axioms UnitResidue
#print axioms CountTotient
#print axioms unit_residue_decide
#print axioms unit_residue_move
#print axioms totient_unique
#print axioms totient_exists
#print axioms unit_residue_prime
#print axioms totient_prime_prefix
#print axioms totient_prime
#print axioms readings_unit
#print axioms CountReadings
#print axioms count_readings
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
