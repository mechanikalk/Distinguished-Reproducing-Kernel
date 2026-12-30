import BFCandidates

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


variable {g h : X}

/-- Cancel a prime from a measured product, retaining which side
    contributed that prime. -/
theorem bf_remove (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hg : rc_count Q e o g)
    (ha : rc_count Q e o a) (pa : am_mul Q e o p a k) (div : CountDvd Q e o g k) :
    CountDvd Q e o g a ∨ ∃ b, rc_count Q e o b ∧ am_mul Q e o p b g ∧
      CountDvd Q e o b a := by
  obtain ⟨z,hz,gz⟩ := div
  have reduce : ∀ {b x y}, rc_count Q e o b → rc_count Q e o y →
      am_mul Q e o p b x → am_mul Q e o x y k → am_mul Q e o b y a := by
    intro b x y hb hy pb xy
    obtain ⟨u,_,by'⟩ := cd_mul w hb hy
    obtain ⟨_,pu,_⟩ := am_total w (ad_axis w pb) u
    have ua := (am_cancel w hp.2.1 pu pa).mpr (am_rev (am_assoc w pb by' xy pu))
    exact am_move w by' am_refl am_refl ua
  rcases count_euclid w hp hg hz gz ⟨a,ha,pa⟩ with left|right
  · obtain ⟨b,hb,pb⟩ := left
    exact .inr ⟨b,hb,pb,z,hz,reduce hb hz pb gz⟩
  obtain ⟨b,hb,pb⟩ := right
  exact .inl ⟨b,hb,aq_comm w (reduce hb hg pb (aq_comm w gz (cd_axis w hz))) (cd_axis w hg)⟩

theorem bf_four (w : rw_marked Q e o f M D P)
    (hn : CountPrime Q e o n) (hg : rc_count Q e o g)
    (nn : am_mul Q e o n n j) (div : CountDvd Q e o g j) :
    SameRow Q g e ∨ SameRow Q g n ∨ SameRow Q g j := by
  have side : ∀ {b}, rc_count Q e o b → CountDvd Q e o b n →
      SameRow Q b e ∨ SameRow Q b n := by
    rintro b hb ⟨y,hy,by'⟩
    rcases hn.2.2.2 b y hb hy by' with be|ye
    · exact .inl be
    exact .inr (am_congr w (am_one_right w (cd_axis w hb)) by' am_refl (am_rev ye))
  rcases bf_remove w hn hg hn.1 nn div with gn|more
  · exact (side hg gn).elim Or.inl (fun eq => .inr (.inl eq))
  obtain ⟨b,hb,nb,bn⟩ := more
  rcases side hb bn with be|eq
  · exact .inr (.inl (am_congr w nb (am_one_right w (ad_axis w nn)) am_refl be))
  exact .inr (.inr (am_congr w nb nn am_refl eq))

/-- Of the divisors of twelve only the unit, two, three and six need
    to be retained. A factor of four goes into the rational square. -/
theorem bf_twelve (w : rw_marked Q e o f M D P)
    (hn : CountPrime Q e o n) (hq : CountPrime Q e o q)
    (nn : am_mul Q e o n n j) (qn : am_mul Q e o q n h)
    (qj : am_mul Q e o q j k) (hg : rc_count Q e o g)
    (div : CountDvd Q e o g k) (byG : BFBy Q e o g r) :
    BFCandidates Q e o n q h r := by
  obtain ⟨z,sq,gz⟩ := byG
  have absorb : ∀ {v}, am_mul Q e o j z v → BPSquare Q e o v := by
    intro v jz
    obtain ⟨u,ru,uu⟩ := sq
    obtain ⟨m,nu,_⟩ := am_total w (ad_axis w nn) u
    exact ⟨m,zr_mul w (zr_whole w (.inl hn.1)) ru nu,rr_square_product w nn uu nu jz⟩
  rcases bf_remove w hq hg (count_mul w hn.1 hn.1 nn) qj div with gj|more
  · rcases bf_four w hn hg nn gj with ge|gn|eq
    · obtain ⟨u,ru,uu⟩ := sq
      exact .inl ⟨u,ru,am_move w uu am_refl am_refl (am_congr w am_one_left gz (am_rev ge) am_refl)⟩
    · exact .inr (.inl ⟨z,sq,am_move w gz gn am_refl am_refl⟩)
    exact .inl (absorb (am_move w gz eq am_refl am_refl))
  obtain ⟨b,hb,qb,bj⟩ := more
  rcases bf_four w hn hb nn bj with be|bn|eq
  · have gq := am_congr w qb (am_one_right w (ad_axis w qn)) am_refl be
    exact .inr (.inr (.inl ⟨z,sq,am_move w gz gq am_refl am_refl⟩))
  · exact .inr (.inr (.inr ⟨z,sq,am_move w gz (am_congr w qb qn am_refl bn) am_refl am_refl⟩))
  obtain ⟨v,jz,_⟩ := am_total w (am_closed w nn (ad_axis w nn)) z
  obtain ⟨_,qv,_⟩ := am_total w (ad_axis w qn) v
  have row := am_assoc w (am_move w qb am_refl eq am_refl) jz gz qv
  exact .inr (.inr (.inl ⟨v,absorb jz,am_move w qv am_refl am_refl (am_rev row)⟩))

#print axioms bf_remove
#print axioms bf_four
#print axioms bf_twelve
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
