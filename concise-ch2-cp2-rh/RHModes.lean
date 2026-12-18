import RHCasimir

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d x y z t s q u v k m n j : X}
variable {K L : X → X → X → Prop}

/-- The nonreal locus has no exceptional points at zero or one. -/
theorem nonreal_live (w : rw_marked Q e o f M D P)
    (st : IntrinsicSum Q s t e) (nr : ¬ am_star Q e o s s) :
    (¬ SameRow Q s o) ∧ ¬ SameRow Q t o := by
  refine ⟨fun so => nr (am_star_move w am_star_zero (am_rev so) (am_rev so)),?_⟩
  intro tz
  have se := (an_group w).single ((an_group w).reversible.toProbeSum.zero (ra_origin w) s).2
    ((ag_rows w am_refl tz am_refl).mp st)
  exact nr (am_star_move w am_star_one (am_rev se) (am_rev se))

/-- The algebraic ratio s/(1−s) is constructed from the two
    complementary channels. It is unique on the distinguished axis. -/
theorem ratio (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (rs : Aligned Q e s) (st : IntrinsicSum Q s t e) (nr : ¬ am_star Q e o s s) :
    ∃ c, Aligned Q e c ∧ (¬ SameRow Q c o) ∧
      ∀ u, am_mul Q e o u t s ↔ u=c := by
  have rt := az_diff_axis w rs am_unit st
  obtain ⟨ns,nt⟩ := nonreal_live w st nr
  obtain ⟨d,rd,_,_,td,_,_,_⟩ := am_inverse w rt nt
  obtain ⟨c,ds,_⟩ := am_total w rd s
  have rc := am_closed w ds rs
  obtain ⟨a,tc,_⟩ := am_total w rt c
  have as' := am_congr w (am_compose w td ds tc) am_one_left am_refl am_refl
  have ts := am_move w tc am_refl am_refl as'
  refine ⟨c,rc,fun z => ns ((am_zero w ts).mpr (.inr z)),?_⟩
  intro u
  constructor
  · intro us
    exact pin (rw_exact pin rc) ((am_cancel w nt (ah_reverse w rt us) ts).mpr am_refl)
  rintro rfl
  exact ah_reverse w rc ts

/-- The ratio acts centrally on both faces exactly on the line.
    The input mode here is the complementary channel itself. -/
theorem ratio_central (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ i j z, K i j z ↔ ac_compact Q e o i j z)
    (l' : ∀ i j z, L i j z ↔ ac_partner Q e o i j z)
    (rs : Aligned Q e s) (st : IntrinsicSum Q s t e)
    (nt : ¬ SameRow Q t o) (ct : am_mul Q e o c t s) :
    (hs_central K (am_mul Q e o c) ∧ hs_central L (am_mul Q e o c)) ↔ Critical Q e o s := by
  have left := channel_diagonal w pin (.inl k') rs st
  have right := channel_diagonal w pin (.inr l') rs st
  refine (diagonal_iff w k' l' nt ct).symm.trans ⟨?_,?_⟩
  · rintro (⟨z,u,v⟩|⟨z,u,v⟩)
    · exact left.mp ⟨z,v,u⟩
    exact right.mp ⟨z,v,u⟩
  intro line
  obtain ⟨z,u,v⟩ := left.mpr line
  exact .inl ⟨z,v,u⟩

/-- Produce both return loops at every nonzero mode. The reciprocal
    closes everywhere. Its agreement with the calculated adjoint is
    precisely the critical-line test for this ratio. -/
theorem mode_test (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ i j z, K i j z ↔ ac_compact Q e o i j z)
    (l' : ∀ i j z, L i j z ↔ ac_partner Q e o i j z)
    (rs : Aligned Q e s) (st : IntrinsicSum Q s t e) (nr : ¬ am_star Q e o s s) :
    ∃ c, am_mul Q e o c t s ∧ (∀ u, am_mul Q e o u t s → u=c) ∧
      ((hs_central K (am_mul Q e o c) ∧ hs_central L (am_mul Q e o c)) ↔ Critical Q e o s) ∧
      ∀ x, (¬ SameRow Q x o) → ∃ m r y z v,
        am_star Q e o c m ∧ am_mul Q e o c r e ∧ am_mul Q e o c x y ∧
        am_mul Q e o m y z ∧ am_mul Q e o r y v ∧ SameRow Q v x ∧
        (SameRow Q z v ↔ Critical Q e o s) := by
  obtain ⟨c,rc,nc,unique⟩ := ratio w pin rs st nr
  have ct := (unique c).mpr rfl
  have cent := ratio_central w pin k' l' rs st (nonreal_live w st nr).2 ct
  refine ⟨c,ct,fun u => (unique u).mp,cent,?_⟩
  intro x nx
  obtain ⟨_,m,r,y,z,v,cm,_,cr,xy,yz,yv,vx,_,both,_⟩ := packet w k' l' rc nc nx
  exact ⟨m,r,y,z,v,cm,cr,xy,yz,yv,vx,both.trans cent⟩

/-- Produce nonreal points on and off the critical line, using the
    quarter-turn supplied by the marked geometry. This also witnesses
    the failure of a reciprocal-only test. -/
theorem line_examples (w : rw_marked Q e o f M D P) :
    (∃ s, Aligned Q e s ∧ (¬ am_star Q e o s s) ∧ Critical Q e o s) ∧
    (∃ s, Aligned Q e s ∧ (¬ am_star Q e o s s) ∧ ¬ Critical Q e o s) ∧
    (am_star Q e o o o ∧ ¬ Critical Q e o o) := by
  have g := an_group w
  have zero := g.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨n,en,_⟩ := g.inverse e
  obtain ⟨i,j,_,_,_,_,_,_,ne,ij,opp,_⟩ := an_quarter w en
  have ri := am_star_axis w ij
  have rj := am_star_axis w (am_star_rev w ij)
  have live := am_one_live w
  refine ⟨?_,⟨i,ri,fun real => ne (am_star_congr w real ij am_refl),?_⟩,
          am_star_zero,?_⟩
  · obtain ⟨b,ee⟩ := g.reversible.toProbeSum.total e e
    obtain ⟨h,rh,_,_,bh,_,_,_⟩ :=
      am_inverse w (an_sum_axis w am_unit am_unit ee) (ri_two_live w ee)
    have hh := (ri_double w ee).mp bh
    have real := (real_double w rh hh).mp am_star_one
    obtain ⟨s,rs,hi,_⟩ := ah_sum w rh ri
    obtain ⟨t,_,hj,_⟩ := ah_sum w rh rj
    have star := ap_star_add w real ij hi hj
    have split := raq_medial w hh opp hi hj (zero e).2
    exact ⟨s,rs,fun same => ne (g.cancel hi hj (am_star_congr w same star am_refl)),
      t,star,split⟩
  · intro line
    exact live (g.single ((line_at w ij).mp line) opp)
  intro line
  exact live (g.single ((line_at w am_star_zero).mp line) (zero o).2)

#print axioms mode_test
#print axioms line_examples
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
