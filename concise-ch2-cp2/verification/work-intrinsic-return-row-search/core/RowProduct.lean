import ReturnOrderNumerals
import ReturnArithmeticTables

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable {X : Type} {Q R M D P : X → X → Prop}
variable {e o f x y z : X} {K L : X → X → X → Prop}

/-- Two presentations can have different contacts. For the arithmetic
    interpretation we compare only equality of rows and addition. -/
def sr_agree (R Q : X → X → Prop) :=
  (∀ a b, SameRow R a b ↔ SameRow Q a b) ∧
  ∀ a b c, IntrinsicSum R a b c ↔ IntrinsicSum Q a b c

theorem sr_self (Q : X → X → Prop) : sr_agree Q Q :=
  ⟨fun _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩

theorem sr_faces (w : rw_marked Q e o f M D P)
    (k : ∀ a b c, K a b c ↔ ac_compact Q e o a b c)
    (l : ∀ a b c, L a b c ↔ ac_partner Q e o a b c) :
    sr_agree (Links K) Q ∧ sr_agree (Links L) Q := by
  have direct {N : X → X → Prop} (d : Equivalent Q N) : sr_agree N Q :=
    ⟨fun a b => (d.row a b).symm,fun a b c => (d.sum a b c).symm⟩
  have reverse {N : X → X → Prop} (d : Equivalent (po_flip Q o) N) : sr_agree N Q :=
    ⟨fun a b => (d.row a b).symm.trans (mi_rows w.1 (an_map w).1),
     fun a b c => (d.sum a b c).symm.trans ((an_flip w).2.2.1 a b c)⟩
  rcases au_pair w k l with ⟨a,b⟩|⟨a,b⟩
  · exact ⟨direct a,reverse b⟩
  exact ⟨reverse b,direct a⟩

theorem sr_numeral (d : sr_agree R Q) (e o : X) (n : Nat) (x : X) :
    rnum_at R e o n x ↔ rnum_at Q e o n x := by
  induction n generalizing x with
  | zero => exact d.1 x o
  | succ n ih =>
    constructor
    · rintro ⟨a,h,s⟩
      exact ⟨a,(ih a).mp h,(d.2 a e x).mp s⟩
    rintro ⟨a,h,s⟩
    exact ⟨a,(ih a).mpr h,(d.2 a e x).mpr s⟩

theorem sr_count (d : sr_agree R Q) (e o : X) (x : X) :
    rc_count R e o x ↔ rc_count Q e o x := by
  constructor
  · intro h
    obtain ⟨n,r⟩ := rnum_cover h
    exact rnum_count ((sr_numeral d e o n x).mp r)
  intro h
  obtain ⟨n,r⟩ := rnum_cover h
  exact rnum_count ((sr_numeral d e o n x).mpr r)

/-- Least relation generated from (zero,zero) by adding the unit in
    the first coordinate and the factor in the second coordinate. -/
def sr_product (R : X → X → Prop) (e o x y z : X) :=
  ∀ S : X → X → Prop,
    (∀ i a, SameRow R i o → SameRow R a o → S i a) →
    (∀ i a j b, S i a → IntrinsicSum R i e j → IntrinsicSum R a x b → S j b) →
    S y z

/-- The invariant records the loop counter and the accumulated sum.
    The converse constructs the whole loop using only finitely many
    existence eliminations. No selection of row representatives is used. -/
theorem sr_multiply (w : rw_marked Q e o f M D P) (d : sr_agree R Q)
    {m n : Nat} (u : rnum_at Q e o m x) (v : rnum_at Q e o n y) :
    sr_product R e o x y z ↔ rnum_at Q e o (m * n) z := by
  constructor
  · intro product
    have h : ∃ t, rnum_at Q e o t y ∧ rnum_at Q e o (m * t) z := by
      apply product (fun i a => ∃ t, rnum_at Q e o t i ∧ rnum_at Q e o (m * t) a)
      · exact fun i a r s => ⟨0,(d.1 i o).mp r,(d.1 a o).mp s⟩
      rintro i a j b ⟨t,hi,ha⟩ ij ab
      exact ⟨t.succ,rnum_step hi ((d.2 i e j).mp ij),
        rnum_add w ha u ((d.2 a x b).mp ab)⟩
    obtain ⟨t,tv,prod⟩ := h
    have eq := rnum_faithful w tv v am_refl
    exact eq ▸ prod
  intro prod S start step
  induction n generalizing y z with
  | zero => exact start y z ((d.1 y o).mpr v) ((d.1 z o).mpr prod)
  | succ n ih =>
    obtain ⟨i,r,inc⟩ := v
    obtain ⟨a,ha⟩ := rnum_total w (m * n)
    exact step i a y z (ih r ha) ((d.2 i e y).mpr inc)
      ((d.2 a x z).mpr ((rnum_add_iff w ha u).mpr prod))

/-- The repeated sum and the independently recovered geometric product
    agree on every pair of generated counting rows and every output. -/
theorem sr_geometric (w : rw_marked Q e o f M D P) (d : sr_agree R Q)
    (u : rc_count R e o x) (v : rc_count R e o y) :
    sr_product R e o x y z ↔ am_mul Q e o x y z := by
  obtain ⟨m,a⟩ := rnum_cover ((sr_count d e o x).mp u)
  obtain ⟨n,b⟩ := rnum_cover ((sr_count d e o y).mp v)
  exact (sr_multiply w d a b).trans (rnum_mul_iff w a b).symm

#print axioms sr_agree
#print axioms sr_self
#print axioms sr_faces
#print axioms sr_numeral
#print axioms sr_count
#print axioms sr_product
#print axioms sr_multiply
#print axioms sr_geometric
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
