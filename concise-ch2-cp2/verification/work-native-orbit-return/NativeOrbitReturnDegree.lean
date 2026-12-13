import NativeOrbitReturnFrame

/-! A recognized diagonal expansion returns precisely when the scan succeeds and
the unit diagonal has only one label. A single cell with a generated factor
larger than one can also distinguish all the candidate powers. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus Times)
open Projective (Mark)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o x y t u v a b z k j d : X}

theorem minimal_links_iff :
    MinimalReturn (Links K) K e f o ↔ ReturnsAt K e f o :=
  (minimal_observed_iff.trans observed_recognized_iff).trans
    ⟨fun v => datum_returns_at v.1,fun r => ⟨r.datum,datum_links r.datum⟩⟩

theorem diagonal_return_iff (g : DiagonalClosed (Links K) K e f o) :
    ReturnsAt K e f o ↔ HasReturn (Links K) K e f o ∧
      ∀ u v, K e e u → K e e v → u=v := by
  constructor
  · intro r
    exact ⟨(minimal_links_iff.mpr r).1.2,datum_functional r.datum e e⟩
  rintro ⟨h,one⟩
  refine minimal_links_iff.mp ⟨⟨g,h⟩,?_⟩
  intro L l sub
  obtain ⟨v,lv,_⟩ := l.2
  exact (g.subset l.1).mpr fun u ku => (one u v ku (sub e e v lv)).symm ▸ lv

/-- Multiplication by a generated point at least two cannot take a mark to one. -/
theorem successor_factor_ne_unit (p : Spine Q e f o) (a : Anchor Q e)
    (s : SuccessorPoint Q e d) (step : Plus Q e f d e b) (m : Mark Q e x) :
    ¬ Times Q e f x b e := by
  obtain ⟨k,mk,kd⟩ := s
  have add := p.incidence.projective_plus p.moves
  have mb := (mk.step kd).step ((add _ _ _).mpr step)
  have ops := Seed.moves p.incidence p.moves
  have re : Radial Q e e := .inl rfl
  rcases Seed.mark_cases m with zero|⟨y,my,inc⟩
  · intro bad
    obtain rfl := p.pin zero
    exact p.unit ((p.incidence.rays.single (p.times_zero_left mb.radial) bad) ▸ p.origin)
  intro bad
  obtain ⟨j,jb⟩ := p.product my.radial mb.radial
  have mj := mark_mul p my mb jb
  have je := p.right_dist ((add _ _ _).mp inc) jb (p.unit_left mb.radial) bad
  obtain ⟨w,jd⟩ := ops.sum_exists p.origin mj.radial (mk.step kd).radial
  obtain ⟨_,we⟩ := ops.sum_exists p.origin jd.1 re
  obtain rfl := p.plus_assoc jd step we je
  have wo := ops.cancel p.origin (ops.commute p.origin we) (ops.plus_zero re p.origin)
  obtain ⟨u,jk⟩ := ops.sum_exists p.origin mj.radial mk.radial
  obtain ⟨_,ue⟩ := ops.sum_exists p.origin jk.1 re
  obtain rfl := p.plus_assoc jk ((add _ _ _).mp kd) ue jd
  exact no_return p a (mark_add p mj mk jk) ((add _ _ _).mpr ue) (wo.symm ▸ p.origin)

/-- A power of any such factor identifies its exponent. -/
theorem successor_factor_injective (p : Spine Q e f o) (a : Anchor Q e)
    (s : SuccessorPoint Q e d) (step : Plus Q e f d e b)
    (u : Projective.exponent Q e b j t) (v : Projective.exponent Q e b k t) : j=k := by
  have add := p.incidence.projective_plus p.moves
  have mul := p.incidence.projective_times p.moves
  have md : Mark Q e d := by
    obtain ⟨_,m,n⟩ := s
    exact m.step n
  have mb := md.step ((add _ _ _).mpr step)
  have nb := no_return p a md ((add _ _ _).mpr step)
  have marked {i z} (g : Projective.exponent Q e b i z) : Mark Q e z :=
    g.2 (fun _ w => Mark Q e w) (fun _ _ => depth_unit p)
      (fun _ _ _ _ prev _ r => mark_mul p prev mb ((mul _ _ _).mp r))
  refine Projective.exponent_induction u
    (fun i z => ∀ l, Projective.exponent Q e b l z → i=l) ?_ ?_ k v
  · intro i hi l g
    rcases rec_cases g.2 with init|⟨_,_,r,_,last⟩
    · exact (p.pin hi).trans (p.pin init.1).symm
    exact (successor_factor_ne_unit p a s step (marked ⟨step.1,r⟩) ((mul _ _ _).mp last)).elim
  intro i h x y prev ih inc prod l g
  have xb := (mul _ _ _).mp prod
  rcases rec_cases g.2 with init|⟨_,_,r,inc',last⟩
  · exact (successor_factor_ne_unit p a s step (marked prev) (init.2 ▸ xb)).elim
  obtain rfl := p.cancel_right nb xb ((mul _ _ _).mp last)
  obtain rfl := ih _ ⟨step.1,r⟩
  exact p.incidence.single p.moves ((add _ _ _).mp inc) ((add _ _ _).mp inc')

/-- Inclusion of the labels at one calibrated cell implies inclusion everywhere. -/
theorem DiagonalClosed.calibration_subset {L : X → X → X → Prop}
    (g : DiagonalClosed Q K e f o) (l : DiagonalClosed Q L e f o)
    (s : SuccessorPoint Q e d) (step : Plus Q e f d e b)
    (cell : Projective.form Q e true x y b) :
    Subtable K L ↔ ∀ z, K x y z → L x y z := by
  have p := g.1.spine
  have a := g.1.contact
  have ar := shear_arithmetic p a g.order
  refine ⟨fun sub => sub x y,fun sub u v w k => ?_⟩
  obtain ⟨j,m,h⟩ := (g.classify u v w).mp k
  have mj : Mark Q e j := by
    obtain ⟨_,n,inc⟩ := m.1
    exact n.step inc
  obtain ⟨t,_,power,_⟩ := ar.iterate step.1 mj
  have hit := (g.member m.1).mp m x y t ⟨b,(row_factor p a x y b).mpr cell,power⟩
  obtain ⟨i,mi,c,fac,pow⟩ := (l.classify x y t).mp (sub t hit)
  obtain ⟨_,_,_,only⟩ := form_value p true x y
  obtain rfl := (only _ ((row_factor p a x y c).mp fac)).trans (only _ cell).symm
  obtain rfl := successor_factor_injective p a s step
    ((ar.powers _ _ _).mp power) ((ar.powers _ _ _).mp pow)
  exact (l.member mi.1).mp mi u v w h

/-- One cubic label and uniqueness at that same cell suffice. -/
theorem calibration_return_iff (g : DiagonalClosed (Links K) K e f o)
    (s : SuccessorPoint (Links K) e d) (step : Plus (Links K) e f d e b)
    (cell : Projective.form (Links K) e true x y b) :
    ReturnsAt K e f o ↔ (∃ z, K x y z ∧ Cube (Links K) e b z) ∧
      ∀ u v, K x y u → K x y v → u=v := by
  have p := g.1.spine
  have eq := (renew_exact g.tests).both.2.1
  have r := (renew_returning g.tests).1
  have one := datum_functional (renew_datum g.tests)
  constructor
  · intro m
    obtain ⟨z,_,v,_⟩ := dual_value p g.1.contact g.order true x y
    have sub := g.return_iff.mp ((diagonal_return_iff g).mp m).1
    refine ⟨⟨z,sub x y z ((eq x y z).mpr v),?_⟩,datum_functional m.datum x y⟩
    obtain ⟨c,form,cube⟩ := v
    obtain ⟨_,_,_,only⟩ := form_value p true x y
    exact (only c form).trans (only b cell).symm ▸ cube
  rintro ⟨⟨z,k,cube⟩,single⟩
  have v := (eq x y z).mpr ⟨b,cell,cube⟩
  have lo := (r.calibration_subset g s step cell).mpr fun u h => (one x y z u v h) ▸ k
  have hi := (g.calibration_subset r s step cell).mpr fun u h => (single z u k h) ▸ v
  exact (diagonal_return_iff g).mpr ⟨g.return_iff.mpr lo,fun u w l t =>
    one e e u w (hi e e u l) (hi e e w t)⟩

/-- The off-diagonal cell (2,1) always exists. Its required label is the cube of 3. -/
theorem off_diagonal_return (g : DiagonalClosed (Links K) K e f o) :
    ∃ h j, Plus (Links K) e f e e h ∧ Plus (Links K) e f h e j ∧ h≠e ∧
      (ReturnsAt K e f o ↔ (∃ z, K h e z ∧ Cube (Links K) e j z) ∧
        ∀ u v, K h e u → K h e v → u=v) := by
  have p := g.1.spine
  have ops := Seed.moves p.incidence p.moves
  have re : Radial (Links K) e e := .inl rfl
  obtain ⟨h,two⟩ := ops.sum_exists p.origin re re
  obtain ⟨j,three⟩ := ops.sum_exists p.origin two.1 re
  exact ⟨h,j,two,three,fun hEq => adjacent_distinct p two hEq.symm,
    calibration_return_iff g (second_point p two) three (p.unit_form (ops.commute p.origin three))⟩

#print axioms minimal_links_iff
#print axioms diagonal_return_iff
#print axioms successor_factor_ne_unit
#print axioms successor_factor_injective
#print axioms DiagonalClosed.calibration_subset
#print axioms calibration_return_iff
#print axioms off_diagonal_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
