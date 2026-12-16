import NativeIncidenceHeightSelection
import NativeIncidenceHeightWitness

/-! The fourth power of the doubled unit occurs at no stage of the height
reading. It excludes early readings but violates the upper bound. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Radial Plus Times)
open PencilMoves (product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e f o h a b t : X}

theorem OrbitSource.fourth_unreadable (s : OrbitSource K e f o)
    (two : Plus (Links K) e f e e h) (sq : Times (Links K) e f h h a)
    (cu : Times (Links K) e f a h b) (pow : Times (Links K) e f b h t)
    (F : (X → Prop) → Prop) : ¬ RowReading (Links K) e e e F t := by
  have p := s.site.2.2
  have fresh : NoReturn (Links K) e := no_return p s.unsigned.1
  have live := fresh (depth_unit p) ((p.incidence.projective_plus p.moves _ _ _).mpr two)
  have mh := mark_add p (depth_unit p) (depth_unit p) two
  have mb := mark_mul p (mark_mul p mh mh sq) mh cu
  obtain ⟨be,bh,ba⟩ := height_gap p s.unsigned.1 two sq cu
  intro r
  rcases s.stage_cases two sq cu r with eq|eq|eq|⟨eq,_⟩
  · exact marked_double_ne_unit p fresh two mb (eq ▸ pow)
  · exact be (p.cancel_right live (eq ▸ pow) (p.unit_left two.1))
  · exact bh (p.cancel_right live (eq ▸ pow) sq)
  · exact ba (p.cancel_right live (eq ▸ pow) cu)

theorem OrbitSource.fourth_bounds (s : OrbitSource K e f o)
    (two : Plus (Links K) e f e e h) (sq : Times (Links K) e f h h a)
    (cu : Times (Links K) e f a h b) (pow : Times (Links K) e f b h t)
    (cell : ∀ z, K e e z ↔ z=t) : FillsHeight K ∧ ¬ WithinHeight K := by
  have no := s.fourth_unreadable two sq cu pow
  constructor
  · intro u z mark hit F _
    have ue := (s.unit_only u).mp mark
    subst u
    exact ((cell z).mp hit).symm ▸ no F
  intro cap
  obtain ⟨F,r⟩ := cap e t ((s.unit_only e).mpr rfl) ((cell t).mpr rfl)
  exact no F r

theorem high_source (d : DualTests Q e f o) :
    ∃ L, OrbitSource L e f o ∧ Equivalent Q (Links L) ∧ FillsHeight L ∧ ¬ WithinHeight L := by
  have p := d.1.geometry.spine
  have ops := Seed.moves p.incidence p.moves
  have re : Radial Q e e := .inl rfl
  obtain ⟨h,two⟩ := ops.sum_exists p.origin re re
  obtain ⟨j,three⟩ := ops.sum_exists p.origin two.1 re
  obtain ⟨k,four⟩ := ops.sum_exists p.origin three.1 re
  obtain ⟨a,sq⟩ := p.product two.1 two.1
  obtain ⟨b,cu⟩ := p.product (product_axis sq) two.1
  obtain ⟨t,pow⟩ := p.product (product_axis cu) two.1
  obtain ⟨s,eq,cell,_⟩ := fourth_witness d two three four sq cu pow
  have r := s.site.2.2
  have add := (r.incidence.projective_plus r.moves e e h).mp
    ((eq.plus e e e h).mp ((p.incidence.projective_plus p.moves e e h).mpr two))
  have mul {x y z : X} (m : Times Q e f x y z) :
      Times (Links (AtIndex Q e f o k)) e f x y z :=
    (r.incidence.projective_times r.moves x y z).mp
      ((eq.times e x y z).mp ((p.incidence.projective_times p.moves x y z).mpr m))
  exact ⟨_,s,eq,s.fourth_bounds add (mul sq) (mul cu) (mul pow) cell⟩

#print axioms OrbitSource.fourth_unreadable
#print axioms OrbitSource.fourth_bounds
#print axioms high_source
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
