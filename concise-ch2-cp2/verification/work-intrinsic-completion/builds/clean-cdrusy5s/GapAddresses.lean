import GapFold

/- Pinpoint the missing tests in the original table. The correspondence
   of observations is proved before any limit or filling hypothesis. -/
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile


open NativeIncidenceDiagram (PointReached PointTests LeanPencils SparseTests PointGround)
open NativeClosureProof (Holds)

theorem phase_turning (s : OrbitSource K e f o) (twin : TwinRepresentative (Links K) e f)
    (u : CoordinateRecovery (Links K) e f o i) : Basis.Turning (Links K) e f i := by
  have g := (central_image s i).mpr ((central_frames s i).mpr u)
  exact (generator_iff (twin_mobile s.diagonal.tests twin)).mp ((phase_tests_generator u.phase).mpr g)

theorem point_observation (s : OrbitSource K e f o) (twin : TwinRepresentative (Links K) e f)
    (u : CoordinateRecovery (Links K) e f o i) (x : X) :
    Continuity.Realized (Links K) e x ↔ PointReached (Links K) e f i x := by
  have m := twin_mobile s.diagonal.tests twin
  have t := phase_turning s twin u
  have p := t.panel
  have clean := Direction.clean p (s.site.2.2.sweep.rays (normalized_unit p))
  have b : Basis.Basic (Links K) e f i := ⟨p,p.no_return clean,t.turn⟩
  exact (Continuity.realized_iff m t).trans (Basis.visits_iff b x)

theorem address_thirteen_iff (s : OrbitSource K e f o) (twin : TwinRepresentative (Links K) e f)
    (u : CoordinateRecovery (Links K) e f o i) :
    let Q := Links K
    unionMeaning Q e f i 13 ↔ InfiniteEquation (unionMeaning Q e f i) := by
  apply (union_original (by decide : 13<17)).trans
  have t := phase_turning s twin u
  constructor
  · intro h
    exact geometric_fixed_iff.mpr
      ⟨fun _ => t.panel.moves.grid,fun _ => ⟨t.no_box,h⟩,
        fun _ => ⟨t.panel.moves,t.panel.reflection,t.panel.projection⟩⟩
  exact fun h => h.geometry.point.limits

theorem missed_addresses (s : OrbitSource K e f o) (twin : TwinRepresentative (Links K) e f)
    (u : CoordinateRecovery (Links K) e f o i) (nc : ¬ Continuity.Cover (Links K) e) :
    let V := unionMeaning (Links K) e f i
    V 1 ∧ V 14 ∧ ¬ V 7 ∧ ¬ V 13 ∧ ¬ V 16 ∧
    (∀ n, ¬ V (levels (Links K) e f i n).count) := by
  have t := phase_turning s twin u
  have miss (h : SparseTests (Links K) e f i) : False :=
    nc fun x y rx ry hit => (h.hit x y rx ry hit).imp
      (point_observation s twin u x).mpr (point_observation s twin u y).mpr
  have no (h : PointTests (Links K) e f i) : False :=
    nc fun x y rx ry hit => (h.hit x y rx ry hit).imp
      (point_observation s twin u x).mpr (point_observation s twin u y).mpr
  have bad (h : PointGround (Links K) e f i) : False := no h.limits
  exact ⟨(union_original (by decide : 1<17)).mpr t.panel.moves.grid,
    (union_original (by decide : 14<17)).mpr t.no_box,
    fun h => miss ((union_original (by decide : 7<17)).mp h),
    fun h => no ((union_original (by decide : 13<17)).mp h),
    fun h => bad ((union_original (by decide : 16<17)).mp h),
    fun n h => bad ((union_certificate n).mp h).original.point⟩

/-- At a phase frame, closing just the original grid instruction forces
    all the later checks. Its unique listed premise is PointGround. -/
theorem grid_return_iff (s : OrbitSource K e f o) (twin : TwinRepresentative (Links K) e f)
    (u : CoordinateRecovery (Links K) e f o i) :
    let V := unionMeaning (Links K) e f i
    (V 1 → ∃ r, Listed r ∧ r.2=1 ∧ Holds V r.1) ↔ InfiniteEquation V := by
  intro V
  have t := phase_turning s twin u
  constructor
  · intro step
    have one : V 1 := (union_original (by decide : 1<17)).mpr t.panel.moves.grid
    obtain ⟨r,hr,eq,all⟩ := step one
    have g : Listed ([16],1) := Or.inl (.tail _ (.head _))
    obtain rfl := listed_single_head g hr eq
    have point : PointGround (Links K) e f i :=
      (union_original (by decide : 16<17)).mp (all 16 (.head _))
    exact (address_thirteen_iff s twin u).mp
      ((union_original (by decide : 13<17)).mpr point.limits)
  exact fun h => (h 1).mp

theorem no_support_at_fourteen {V : Nat → Prop} (bad : ¬ V 7) :
    ¬ ∃ r, Listed r ∧ r.2=14 ∧ Holds V r.1 := by
  rintro ⟨r,hr,eq,all⟩
  have g : Listed ([0,1,2,3,4,5,6,7],14) := by
    left
    unfold extended rules
    repeat' first | exact .head _ | apply List.Mem.tail
  obtain rfl := listed_single_head g hr eq
  exact bad (all 7 (LocalCheck.present_iff.mp rfl))

#print axioms grid_return_iff
#print axioms no_support_at_fourteen
#print axioms phase_turning
#print axioms point_observation
#print axioms address_thirteen_iff
#print axioms missed_addresses
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
