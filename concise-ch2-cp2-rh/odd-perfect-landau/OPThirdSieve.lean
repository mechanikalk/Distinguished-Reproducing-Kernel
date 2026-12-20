import OPThirdGap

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

/-- At x = m+2u with 0 < u ≤ m, the earlier even norms through m
    already exclude every prime through m+u. The offset test only
    has to cover the remaining distance u. -/
theorem op_third_sieve (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hm : rc_count Q e o m) (hu : rc_count Q e o u) (nu : ¬ SameRow Q u o)
    (um : Within Q e o u m) (mu : IntrinsicSum Q m u v) (vu : IntrinsicSum Q v u x)
    (uu : am_mul Q e o u u h) (he : IntrinsicSum Q h e i) (hk : rc_count Q e o k)
    (ke : IntrinsicSum Q k e l) (ll : IntrinsicSum Q l l j) (vj : am_mul Q e o v j q)
    (small : Within Q e o i q) (dx : CountDvd Q e o d x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b) (dr : IntrinsicSum Q x x r) :
    CountPrime Q e o b ↔
      (∀ y c s, rc_count Q e o y → CountDvd Q e o d y → Within Q e o y m →
        am_mul Q e o y y c → IntrinsicSum Q c e s → CountCoprime Q e o b s) ∧
      ∀ t z, rc_count Q e o t → Within Q e o t k → IntrinsicSum Q r t z →
        ¬ ∃ y c s n g, rc_count Q e o y ∧ am_mul Q e o y y c ∧ IntrinsicSum Q c e s ∧
          am_mul Q e o t z s ∧ IntrinsicSum Q x t n ∧ IntrinsicSum Q y e g ∧
          Smaller Q e o g n := by
  have hv := count_add w hm hu mu
  have hx := count_add w hv hu vu
  have nx : ¬ SameRow Q x o := fun xo => nu
    (ro_proper w (roc_nonnegative w hv) (roc_nonnegative w hu)
      ((ag_rows w am_refl am_refl xo).mp vu)).2
  have test := op_gap_sieve w two hv hu vu uu he hk ke ll vj small dx nx xx ae dr
  constructor
  · intro prime
    refine ⟨?_,(test.mp prime).2⟩
    intro y c s hy dy ym yy ce
    have vx : Smaller Q e o v x := ⟨u,hu,nu,vu⟩
    have yx := (op_bound w hx hy).resolve_left (fun xy =>
      read_no_back w vx (within_trans w xy (within_trans w ym ⟨u,hu,mu⟩)))
    exact (op_history w two hx nx dx xx ae).mp prime y c s hy dy yx yy ce
  rintro ⟨clear,miss⟩
  refine test.mpr ⟨?_,miss⟩
  intro p hp pv pb
  have nm : ¬ SameRow Q m o := by
    intro mo
    obtain ⟨g,hg,ug⟩ := um
    exact nu (ro_proper w (roc_nonnegative w hu) (roc_nonnegative w hg)
      ((ag_rows w am_refl am_refl mo).mp ug)).1
  have px := within_trans w pv (show Within Q e o v x from ⟨u,hu,vu⟩)
  obtain ⟨_,_,_,_,vp⟩ := op_third_gap w two hm nm hu um mu vu hx dx xx ae hp px pb clear
  exact read_no_back w vp pv

#print axioms op_third_sieve
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
