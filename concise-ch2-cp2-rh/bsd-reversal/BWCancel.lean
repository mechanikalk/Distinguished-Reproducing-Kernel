import BNReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f p a x y u v n j k : X}

/-- The gap between the scaled counts is the scale times the original
    gap. A prime missing the scale must therefore divide the gap. -/
theorem bw_cancel (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (ha : rc_count Q e o a)
    (pa : ¬ CountDvd Q e o p a) (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (ax : am_mul Q e o a x u) (ay : am_mul Q e o a y v) :
    CongruentCount Q e o p u v ↔ CongruentCount Q e o p x y := by
  constructor
  · intro uv
    obtain ⟨d,hd,gap⟩ := rc_distance w hx hy
    obtain ⟨r,hr,ar⟩ := cd_mul w ha hd
    have pr : CountDvd Q e o p r := by
      rcases gap with xd|yd
      · exact residue_gap_dvd w hp.1 hr (ag_distrib w xd ax ar ay) uv
      exact residue_gap_dvd w hp.1 hr (ag_distrib w yd ay ar ax) (residue_symm uv)
    obtain ⟨s,hs,ps⟩ := (count_euclid w hp ha hd ar pr).resolve_left pa
    rcases gap with xd|yd
    · exact residue_add_multiple w hx hp.1 hp.2.1 hs ps xd
    exact residue_symm (residue_add_multiple w hy hp.1 hp.2.1 hs ps yd)
  intro xy
  exact residue_mul w hp.1 hp.2.1 (residue_of_row w hp.1 hp.2.1 ha am_refl) xy ax ay

/-- Each prime divisor of the squared cube of two is two. -/
theorem bw_odd (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (two : IntrinsicSum Q e e n)
    (pn : ¬ SameRow Q p n) (nn : am_mul Q e o n n j)
    (jn : am_mul Q e o j n k) (kk : am_mul Q e o k k a) :
    ¬ CountDvd Q e o p a := by
  intro pa
  have hn := rc_succ (count_one w) two
  have hj := count_mul w hn hn nn
  have pk := (bhc_square w hp (count_mul w hj hn jn) kk).mp pa
  obtain ⟨s,hs,ps⟩ := (count_euclid w hp hj hn jn pk).elim
    (bhc_square w hp hn nn).mp (fun h => h)
  have se := (factor_two w hp.1 hs two ps).resolve_left hp.2.2.1
  exact pn (am_congr w (am_one_right w (cd_axis w hp.1)) ps am_refl (am_rev se))

#print axioms bw_cancel
#print axioms bw_odd
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
