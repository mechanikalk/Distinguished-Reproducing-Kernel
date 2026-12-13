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

#print axioms minimal_links_iff
#print axioms diagonal_return_iff
#print axioms successor_factor_ne_unit
#print axioms successor_factor_injective
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
