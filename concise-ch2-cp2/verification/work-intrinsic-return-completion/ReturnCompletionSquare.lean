import ReturnCompletionOrder


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}


variable {L : X → X → X → Prop}
variable {s n g : X}


variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

theorem lub_sq_zero (s : Start Q e f o) (ax : Adjoint Q e f x x) :
    SquareValue Q e f x ↔ NormBelow Q e f o x := by
  have g := s.1.spine
  have w := Seed.moves g.incidence g.moves
  have ox := w.commute g.origin (w.plus_zero ax.1 g.origin)
  constructor
  · exact fun sx => ⟨x,sx,ox⟩
  rintro ⟨_,su,ou⟩
  exact w.cancel g.origin ou ox ▸ su

theorem lub_sq_shift (s : Start Q e f o)
    (l : Plus Q e f z x u) (r : Plus Q e f z y v) :
    NormLess Q e u v ↔ NormLess Q e x y := by
  have g := s.1.spine
  have w := Seed.moves g.incidence g.moves
  have eq := norm_add_iff g l r
  constructor
  · intro h
    exact lub_lt s (eq.mp (lub_le s h)) (fun a =>
      h.2 (g.incidence.single g.moves (a ▸ l : Plus Q e f z y u) r))
  intro h
  exact lub_lt s (eq.mpr (lub_le s h)) (fun a =>
    h.2 (w.cancel g.origin (a ▸ l : Plus Q e f z x v) r))

theorem lub_sq_reverse (s : Start Q e f o)
    (au : Plus Q e f a u o) (bv : Plus Q e f b v o) :
    NormLess Q e u v ↔ NormLess Q e b a := by
  have g := s.1.spine
  have w := Seed.moves g.incidence g.moves
  have ru := ((g.incidence.projective_plus g.moves _ _ _).mpr au).2.1
  have rb := ((g.incidence.projective_plus g.moves _ _ _).mpr bv).1
  obtain ⟨_,ub⟩ := w.sum_exists g.origin ru rb
  exact (lub_sq_shift s (w.commute g.origin ub) bv).symm.trans
    (lub_sq_shift s ub (w.commute g.origin au))

theorem lub_sq_order (s : Start Q e f o)
    (sa : SquareValue Q e f a) (sb : SquareValue Q e f b)
    (aa : Times Q e f a a u) (bb : Times Q e f b b v) :
    NormLess Q e u v ↔ NormLess Q e a b := by
  have g := s.1.spine
  have eq := Range.sq_order g s.from_contact (cx_ab s) sa sb aa bb
  constructor
  · intro h
    exact lub_lt s (eq.mp (lub_le s h)) (fun r =>
      h.2 (g.incidence.rays.single (r ▸ aa : Times Q e f b b u) bb))
  intro h
  exact lub_lt s (eq.mpr (lub_le s h)) (fun r =>
    h.2 (ordered_heat_root_unique g (cx_ab s) sa sb (r ▸ aa : Times Q e f a a v) bb))

/-- A generated probe below a square is detected either directly, for
    negative probes, or by comparing with a signed generated square root. -/
theorem lub_sq_probe (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O)
    (p : lub_dense Q e f o) (q : lub_dense R E F O)
    (m : ge_match Q e f o R E F O T)
    (xi : lub_match Q e f R E F T x I) (xx : Times Q e f x x y)
    (ii : Times R E F I I J) (ma : T a a') :
    NormLess Q e a y ↔ NormLess R E a' J := by
  have g := s.1.spine
  have r := t.1.spine
  have ca := (m.1 ma).1
  have aa := cb_real s ca
  have zz := (ge_match_unit s t m).2
  have zo := lub_generated h s k t m zz
  rcases lub_cases h s aa zo.1 with l|l
  · have sy : SquareValue Q e f y := ⟨x,x,xi.1,xx⟩
    have sj : SquareValue R E F J := ⟨I,I,xi.2.1,ii⟩
    exact ⟨fun _ => norm_strict_left r t.from_contact ((zo.2.2 ma).mp l)
        ((lub_sq_zero t (norm_square_fixed r sj)).mp sj),
      fun _ => norm_strict_left g s.from_contact l
        ((lub_sq_zero s (norm_square_fixed g sy)).mp sy)⟩
  obtain ⟨b,sb,bb⟩ := ge_root h s ((lub_sq_zero s aa).mpr l)
  obtain ⟨b',mb⟩ := m.2.1 b (cb_root ca sb bb)
  have sb' := ge_match_positive h s t m mb sb
  have bb' := (m.2.2.2.2 mb mb ma).mp bb
  rcases lub_cases h s xi.1 zo.1 with xo|ox
  · obtain ⟨u,su,xu⟩ := lub_le s xo
    obtain ⟨u',su',iu⟩ := lub_le t ((lub_compare h s k t p q m xi zo).mp xo)
    obtain ⟨v,_,bv⟩ := cx_mirror g (norm_square_fixed g sb)
    obtain ⟨v',mv⟩ := m.2.1 v (cb_neg (m.1 mb).1 bv)
    have bv' := (m.2.2.2.1 mb mv zz).mp bv
    have left := lub_sq_reverse s ((Seed.moves g.incidence g.moves).commute g.origin bv) xu
    have right := lub_sq_reverse t ((Seed.moves r.incidence r.moves).commute r.origin bv') iu
    exact (lub_sq_order s sb su bb (cx_negative_mul g xu xu xx)).trans
      (left.trans ((lub_compare h s k t p q m xi (lub_generated h s k t m mv)).trans
        (right.symm.trans (lub_sq_order t sb' su' bb' (cx_negative_mul r iu iu ii)).symm)))
  have sx := (lub_sq_zero s xi.1).mpr ox
  have si := (lub_sq_zero t xi.2.1).mpr ((lub_compare_le h s k t p q m zo xi).mp ox)
  exact (lub_sq_order s sb sx bb xx).trans
    ((xi.2.2 mb).trans (lub_sq_order t sb' si bb' ii).symm)

theorem lub_square (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O)
    (p : lub_dense Q e f o) (q : lub_dense R E F O)
    (m : ge_match Q e f o R E F O T)
    (xi : lub_match Q e f R E F T x I) (yj : lub_match Q e f R E F T y J)
    (xx : Times Q e f x x y) : Times R E F I I J := by
  obtain ⟨z,ii⟩ := t.1.spine.product xi.2.1.1 xi.2.1.1
  have yz : lub_match Q e f R E F T y z :=
    ⟨yj.1,norm_square_fixed t.1.spine ⟨I,I,xi.2.1,ii⟩,
      fun ma => lub_sq_probe h s k t p q m xi xx ii ma⟩
  exact lub_unique k t q m yz yj ▸ ii

#print axioms lub_sq_zero
#print axioms lub_sq_shift
#print axioms lub_sq_reverse
#print axioms lub_sq_order
#print axioms lub_sq_probe
#print axioms lub_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
