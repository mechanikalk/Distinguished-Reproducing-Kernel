import NativeOrbitReturnSweep

/-! At a realized compact graph, diagonal samples and orientation determine
when a trial returns exactly. The calculations keep the prescribed origin. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed Direction OrbitPlane
open NativeIncidencePlane (Origin Radial)
open OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i a : X}

/-- The table may orient points toward a different axis. Move both the marked unit
and the column point there, then use the inverse motion of the unit. -/
theorem trials_unmarked_sweep (h : Three Q e f i) (eq : Equivalent Q (Links K))
    (z : Origin (Links K) o) (axis : AxisOrbit K a o) (orient : Orient K a) : Sweep Q e := by
  have core (v : X) (nz : ¬ Origin Q v) :
      ∃ u, LabelOrbit K v u ∧
        OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Partner K a u := by
    obtain ⟨u,act,col⟩ := orient v
    rcases axis.1 u col with rfl|m
    · obtain ⟨_,tr,t⟩ := act
      exact (nz ((eq.origin _).mpr (((Transport.links tr).origin t).mpr z))).elim
    exact ⟨u,act,m⟩
  have p := panel_of_three h
  obtain ⟨b,⟨_,be,eb⟩,pb⟩ := core e p.incidence.unit
  intro x col
  obtain ⟨u,⟨_,tx,xu⟩,pu⟩ := core x (column_nonzero p col)
  obtain ⟨y,uy,_,r⟩ := (Transport.links be).flip.ray eb (axis.2 b u pb pu)
  exact line_transfer eq.reverse ⟨_,y,bridge_chain (Transport.links tx) (Transport.links be).flip,
    ⟨u,xu,uy⟩,r⟩

/-- The same correspondence preserves all entries of both signed tables. -/
theorem joint_signed_sweep (h : Three Q e f i) (sw : Sweep Q e) (x : X) :
    ∃ u S, Radial Q e u ∧ S x u ∧ ∀ b, TableAction (Dual Q e b) S := by
  have p := panel_of_three h
  obtain ⟨u,S,r,act,t⟩ := Direction.row_to_axis p ((sweep_iff p).mp sw) x
  exact ⟨u,S,r,t,fun b => (Direction.action_iff p (Direction.clean p (sw.rays (normalized_unit p)))
    b (fun _ _ _ => Iff.rfl)).mpr act⟩

theorem same_origin_support (h : Three Q e f i) (sw : Sweep Q e) (z : Origin Q o) :
    TotalSupport Q e f o ∧ RayRealization Q e f o ∧ PhaseImage Q e i ∧
      ReturnsAt (Dual Q e true) e f o ∧ Equivalent Q (Links (Dual Q e true)) ∧
      JointSymmetry (Dual Q e true) e f := by
  obtain ⟨⟨j,sup⟩,phase⟩ := total_levels.mp ⟨supported_total.mp h,sw⟩
  obtain ⟨K,m,u,s⟩ := sup.1
  have g := move_tests (links_tests m.datum) u.reverse
  have pin := g.1.geometry.spine.pin z
  subst j
  have d := (tests_pair g).1
  have v := datum_returns_at d
  have a : Equivalent Q (Links (Dual Q e true)) := fun x y =>
    ((tests_reconstruct g).both.1 x y).trans (datum_links d x y).symm
  obtain ⟨out,geom,arith⟩ := ray_return v a
  exact ⟨sup,⟨norm_supported sup,geom,arith,_,v,a,out⟩,phase,v,a,
    (orbit_external_symmetry v a).mpr ((orbit_external_symmetry m u).mp s)⟩

theorem orbit_sweep_norm_step (h : Three Q e f i) :
    Sweep Q e ↔ NormStep Q e f :=
  (sweep_iff (panel_of_three h)).trans ((Basis.centered_reached h).trans (reached_step_iff h))

theorem realizes_links (r : RealizesKernel Q e f i K) : Equivalent Q (Links K) := by
  intro x y
  exact ⟨fun h => .inl ((r.direct_edges _ _).mp h),
    fun k => k.elim (r.direct_edges _ _).mpr
      (fun j => (r.1.symmetric y x).mp ((r.direct_edges _ _).mpr j))⟩

theorem realized_iff (r : RealizesKernel Q e f i K) :
    ReturnsAt K e f o ↔ Origin Q o ∧ Sweep Q e := by
  constructor
  · intro m
    have p := (move_tests (links_tests m.datum) (realizes_links r).reverse).1.geometry.spine
    exact ⟨p.origin,p.sweep⟩
  rintro ⟨z,sw⟩
  obtain ⟨_,_,_,v,a,_⟩ := same_origin_support r.1 sw z
  have g := move_tests (links_tests v.datum) a.reverse
  have d : Equivalent Q (KernelEdges K) := r.direct_edges
  exact datum_returns_at (dual_tests_datum.mpr ⟨move_tests g d, fun x y z =>
    (r.2 x y z).trans ((((panel_of_three r.1).dual_iff true x y z).symm).trans
      (d.dual e true x y z))⟩)

theorem orientation_iff (r : RealizesKernel Q e f i K) :
    Orient K e ↔ Sweep Q e := by
  refine ⟨fun m => orbit_column_sweep (realizes_links r) (fun x _ => m x),fun sw => ?_⟩
  obtain ⟨_,z⟩ := (panel_of_three r.1).reflection.origin
  exact ((realized_iff r).mpr ⟨z,sw⟩).1.2.2.2.1

theorem trial_return (r : RealizesKernel Q e f i K) :
    Trial K e f o ↔ ReturnsAt K e f o :=
  ⟨fun m => (realized_iff r).mpr ⟨((realizes_links r).origin _).mpr m.2.1,
    (orientation_iff r).mp m.2.2.2.1⟩,fun m => m.1⟩

theorem samples_return_equiv (r : RealizesKernel Q e f i K) :
    ReturnsAt K e f o ↔ Origin Q o ∧ MatchingSamples K :=
  (realized_iff r).trans (and_congr Iff.rfl (((sweep_iff (panel_of_three r.1)).trans
    (Basis.centered_reached r.1)).trans ((reach_iff r).symm.trans (samples_all r).symm)))

theorem orbit_support_realized (sup : TotalSupport Q e f o) :
    Sweep Q e ∧ RayRealization Q e f o := by
  obtain ⟨K,m,a,_⟩ := sup.1
  obtain ⟨out,geom,arith⟩ := ray_return m a
  exact ⟨(move_tests (links_tests m.datum) a.reverse).1.geometry.spine.sweep,
    norm_supported sup,geom,arith,K,m,a,out⟩

#print axioms trials_unmarked_sweep
#print axioms joint_signed_sweep
#print axioms same_origin_support
#print axioms orbit_sweep_norm_step
#print axioms realizes_links
#print axioms realized_iff
#print axioms orientation_iff
#print axioms trial_return
#print axioms samples_return_equiv
#print axioms orbit_support_realized
end Concise.NativeIncidenceDiagram.LocalBook.Profile
