import ReturnMacBase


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

theorem mc_mark (s : Start Q e f o) (mi : Projective.Mark Q e i) :
    cb_constructible Q e f o i := by
  have p := s.1.spine
  refine mi.induction (cb_constructible Q e f o) ?_ ?_
  · intro z hz
    exact (p.pin hz).symm ▸ cb_zero
  intro a b _ ca ab
  exact cb_add ca cb_one ((p.incidence.projective_plus p.moves _ _ _).mp ab)

/-- A strict mark bound follows by taking one more unit step. -/
theorem mc_mark_above (s : Start Q e f o) (bound : hr_bounded Q e f)
    (ax : Adjoint Q e f x x) : ∃ i, Projective.Mark Q e i ∧ NormLess Q e x i := by
  have p := s.1.spine
  obtain ⟨i,mi,xi⟩ := bound x ax
  obtain ⟨j,ie⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin mi.radial (adjoint_unit p).1
  exact ⟨j,mi.step ((p.incidence.projective_plus p.moves _ _ _).mpr ie),
    norm_strict_right p s.from_contact xi (hr_raise s ie)⟩

/-- Invert a mark strictly above the reciprocal gap. -/
theorem mc_mark_small (s : Start Q e f o) (bound : hr_bounded Q e f)
    (od : NormLess Q e o d) :
    ∃ r, cb_constructible Q e f o r ∧ NormLess Q e o r ∧ NormLess Q e r d := by
  have p := s.1.spine
  have fd := norm_square_fixed p (lub_cone s (lub_le s od))
  obtain ⟨t,_,_,dt,_,_⟩ := p.two_sided_inverse fd.1 (lub_live s od)
  have ot := lub_pos_inv s od dt
  obtain ⟨i,mi,ti⟩ := mc_mark_above s bound (norm_square_fixed p (lub_cone s (lub_le s ot)))
  have oi := norm_strict_left p s.from_contact ot (lub_le s ti)
  obtain ⟨r,_,_,ir,_,_⟩ := p.two_sided_inverse mi.radial (lub_live s oi)
  exact ⟨r,cb_inv (mc_mark s mi) ir,lub_pos_inv s oi ir,
    (lub_inv_lt s ot oi (cx_ab s dt) ir).mp ti⟩

/-- March from u in equal generated steps smaller than the gap.
    After i steps, either one of the visited points is in the gap
    or the final point u + ri still lies at or below x. -/
theorem mc_mark_walk (h : rf_law Q e o) (s : Start Q e f o)
    (ax : Adjoint Q e f x x) (gap : Plus Q e f x d y)
    (cu : cb_constructible Q e f o u) (ux : NormBelow Q e f u x)
    (cr : cb_constructible Q e f o r) (rd : NormLess Q e r d) (mi : Projective.Mark Q e i) :
    (∃ z, cb_constructible Q e f o z ∧ NormLess Q e x z ∧ NormLess Q e z y) ∨
      ∃ k w, Times Q e f r i k ∧ Plus Q e f u k w ∧ NormBelow Q e f w x := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  have fr := cb_real s cr
  have fu := cb_real s cu
  let hit := ∃ z, cb_constructible Q e f o z ∧ NormLess Q e x z ∧ NormLess Q e z y
  refine mi.induction (fun j => hit ∨
    ∃ k w, Times Q e f r j k ∧ Plus Q e f u k w ∧ NormBelow Q e f w x) ?_ ?_
  · intro z hz
    have zo := p.pin hz
    subst z
    exact .inr ⟨o,u,p.times_zero_right fr.1,g.plus_zero fu.1 p.origin,ux⟩
  intro a b ma ih next
  rcases ih with found|⟨k,w,ra,uk,wx⟩
  · exact .inl found
  have ae := (p.incidence.projective_plus p.moves _ _ _).mp next
  obtain ⟨l,rb⟩ := p.product fr.1 ae.1
  have kr := p.left_dist ae ra (p.unit_right fr.1) rb
  obtain ⟨z,wr⟩ := g.sum_exists p.origin uk.1 fr.1
  have ul := add_chain p uk kr wr
  have cz := cb_add cu (cb_mul cr (cb_add (mc_mark s ma) cb_one ae) rb) ul
  rcases lub_cases h s ax (cb_real s cz) with xz|zx
  · exact .inl ⟨z,cz,xz,lub_step_below s ax gap wx fr rd wr⟩
  exact .inr ⟨l,z,rb,ul,zx⟩

/-- Thermal boundedness yields a witness inside every strict gap.
    Negating a mark supplies a starting point u ≤ x. A mark above
    (x − u)/r guarantees that walking by r crosses x in finitely many
    steps. No supremum or search principle is needed. -/
theorem mc_dense (h : rf_law Q e o) (s : Start Q e f o) (bound : hr_bounded Q e f)
    (ax : Adjoint Q e f x x) (ay : Adjoint Q e f y y) (lt : NormLess Q e x y) :
    ∃ z, cb_constructible Q e f o z ∧ NormLess Q e x z ∧ NormLess Q e z y := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  obtain ⟨d,xd⟩ := g.solve p.origin ax.1 ay.1
  obtain ⟨r,cr,hr,rd⟩ := mc_mark_small s bound (hr_gap_pos s lt xd)
  obtain ⟨a,fa,xa⟩ := cx_mirror p ax
  obtain ⟨b,mb,ab⟩ := bound a fa
  obtain ⟨u,fu,bu⟩ := cx_mirror p (mark_fixed p mb)
  have cu := cb_neg (mc_mark s mb) bu
  obtain ⟨_,xb⟩ := g.sum_exists p.origin ax.1 mb.radial
  have ux := (norm_add_iff p bu (g.commute p.origin xb)).mp ((norm_add_iff p xa xb).mpr ab)
  obtain ⟨v,uv⟩ := g.solve p.origin fu.1 ax.1
  have fv := norm_fixed_gap p fu ax uv
  have fr := cb_real s cr
  have nr := lub_live s hr
  obtain ⟨t,_,rt,_⟩ := p.divide_left fr.1 nr fv.1
  obtain ⟨i,mi,ti⟩ := mc_mark_above s bound (nr_fixed_div p (cx_ab s) fr fv nr rt)
  rcases mc_mark_walk h s ax xd cu ux cr rd mi with found|⟨k,w,ri,uk,wx⟩
  · exact found
  have kv := (norm_add_iff p uk uv).mp wx
  have it := (norm_mul_iff p (unit_central (cx_ab s)) (lub_cone s (lub_le s hr)) nr ri rt).mp kv
  exact False.elim (lub_absurd s ti it)

#print axioms mc_mark
#print axioms mc_mark_above
#print axioms mc_mark_small
#print axioms mc_mark_walk
#print axioms mc_dense
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
