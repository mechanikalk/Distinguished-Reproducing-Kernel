import NativeGenerationDilationColumn
import NativeGenerationShift

/-! A reciprocal panel supplies origin-fixing parallel motions for all
nonzero marks on the first line. In the other direction, the weaker
forward comparison test on one column and the second mark suffices. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
open Seed Direction
open NativeIncidencePlane (Origin Radial Same Grid)
open PencilMoves (zero_axis cancel_factor)
variable {X : Type} {Q M : X → X → Prop} {e f i a b x y u v k : X}

theorem parallel_scale (p : ReciprocalPanel Q e f i) (ra : Radial Q e a)
    (na : ¬ Origin Q a) : Parallel Q (Scale Q e f a) := by
  obtain ⟨hb,m,r,t⟩ := p.toPanel
  refine ⟨m.gram_multiple r t ra,?_,?_⟩
  · intro y
    obtain ⟨_,rb,inv,_⟩ := m.divide t ra na (.inl rfl)
    obtain ⟨_,s⟩ := m.gram_multiple r t rb y
    exact ⟨_,(Direction.phase_scale p ra).mp ((Direction.phase_reverse p inv).mp ((Direction.phase_scale p rb).mpr s))⟩
  · intro k x y u v nk sx sy
    obtain ⟨_,px⟩ := m.pairing_exists r t x k
    obtain ⟨_,py⟩ := m.pairing_exists r t y k
    obtain ⟨_,pu⟩ := m.pairing_exists r t u k
    obtain ⟨_,pv⟩ := m.pairing_exists r t v k
    have dx := m.gram_scale r t hb sx px pu
    have dy := m.gram_scale r t hb sy py pv
    apply (p.probe_rows_iff nk px py).trans
    apply Iff.trans _ (p.probe_rows_iff nk pu pv).symm
    exact ⟨fun eq => (m.full_rays r t).single (eq ▸ dx) dy,
      fun eq => cancel_factor (m.full_rays r t) na (eq ▸ dx) dy⟩

theorem parallel_orbit (p : ReciprocalPanel Q e f i) : ParallelOrbit Q e := by
  intro a ra na
  obtain ⟨_,ho⟩ := p.incidence.origin
  have go := p.incidence.axis ho (zero_axis ho)
  have zero := p.mul_zero ra ho
  exact ⟨_,_,parallel_scale p ra na,ho,⟨ra,_,_,_,_,go,zero,zero,go⟩,
    (Direction.phase_scale p ra).mp (Direction.phase_unit p ra)⟩

theorem Frame.movements_of_maps (h : Frame Q e f) (sw : Sweep Q e)
    (s : Slides Q) (four : Four Q) (maps : ColumnMaps Q e f) : Movements Q e :=
  (ShiftFrame.mk h (reversible_of_origin h.origin s four)).movements_of_column sw maps

theorem Frame.movements_of_orbit (h : Frame Q e f) (sw : Sweep Q e)
    (s : Slides Q) (four : Four Q) (maps : ParallelOrbit Q e) : Movements Q e := by
  have u := ShiftFrame.mk h (reversible_of_origin h.origin s four)
  exact u.movements_of_column sw (u.columns_of_parallel maps)

theorem plane_orbit_iff : PlaneData Q e f ↔
    Frame Q e f ∧ Slides Q ∧ Four Q ∧ ParallelOrbit Q e ∧
      MirrorAt Q e f ∧ Thin Q ∧ Sweep Q e := by
  constructor
  · intro d
    obtain ⟨h,m,r,t,s⟩ := frame_iff.mp d
    obtain ⟨_,g⟩ := Direction.plane_iff.mp d
    exact ⟨h,slides_of_motion m d.tests,four_of_plane d,parallel_orbit g.panel,r,t,s⟩
  · rintro ⟨h,s,c,w,r,t,u⟩
    exact h.plane (h.movements_of_orbit u s c w) r t u

theorem plane_maps_iff : PlaneData Q e f ↔
    Frame Q e f ∧ Slides Q ∧ Four Q ∧ ColumnMaps Q e f ∧
      MirrorAt Q e f ∧ Thin Q ∧ Sweep Q e := by
  constructor
  · intro d
    obtain ⟨h,s,c,w,r,t,u⟩ := plane_orbit_iff.mp d
    have g := ShiftFrame.mk h (reversible_of_origin h.origin s c)
    exact ⟨h,s,c,g.columns_of_parallel w,r,t,u⟩
  · rintro ⟨h,s,c,w,r,t,u⟩
    exact h.plane (h.movements_of_maps u s c w) r t u

#print axioms parallel_scale
#print axioms parallel_orbit
#print axioms Frame.movements_of_maps
#print axioms Frame.movements_of_orbit
#print axioms plane_orbit_iff
#print axioms plane_maps_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
