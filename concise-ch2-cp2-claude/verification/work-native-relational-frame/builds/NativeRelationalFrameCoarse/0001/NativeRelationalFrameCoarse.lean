import NativeProjectiveBalanceDual

/-! On the axis, reach supplies all nonzero multipliers. Away from the
axis, any move gives a scale and one scale at each nonzero parameter
suffices for the pairing test. The entire walk therefore transfers
without identifying the motion relations on arbitrary points. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational
open Seed Generation
open NativeIncidencePlane (Radial Times)
variable {X : Type} {K L : X → X → X → Prop}
variable {e f o a x y z : X}

variable (p : Spine (KernelEdges K) e f o)
include p

theorem spine_test (h : Projective.pairing (KernelEdges K) e x y a) : Test K e o x y a := by
  refine ⟨h.1,?_⟩
  rintro t u ⟨_,_,j,mt,my⟩
  exact (h.2 t u (move_scale p j.rows j.left mt my)).symm

theorem reach_test_iff (r : Reach K e o) :
    Test K e o x y a ↔ Projective.pairing (KernelEdges K) e x y a := by
  refine ⟨fun h => ?_,spine_test p⟩
  obtain ⟨b,rb,g,_⟩ := pair_value p x y
  suffices a=b from this.symm ▸ g
  apply p.axis_unique h.1 rb
  intro t rt
  rcases p.split rt with zt|nt
  · exact ⟨fun j => (zt _ (p.symmetric j)).elim,fun j => (zt _ (p.symmetric j)).elim⟩
  obtain ⟨M,N,j,mt,_⟩ := r t rt nt
  obtain ⟨u,my⟩ := j.rows.total y
  have mv : Move K e o t y u := ⟨M,N,j,mt,my⟩
  exact (h.2 t u mv).symm.trans ((spine_test p g).2 t u mv)

theorem reach_apply_iff (r : Reach K e o) :
    Apply K e o a x y ↔ Times (KernelEdges K) e f a x y := by
  constructor
  · rintro ⟨rx,⟨rfl,rfl⟩|⟨_,_,j,ma,mx⟩⟩
    · exact p.times_zero_left rx
    · exact p.parallel_product j.rows j.left ma rx mx
  · intro ax
    obtain ⟨ra,rx⟩ := product_axes ax
    refine ⟨rx,?_⟩
    rcases p.split ra with za|na
    · obtain rfl := p.pin za
      exact .inl ⟨rfl,p.incidence.rays.single ax (p.times_zero_left rx)⟩
    obtain ⟨_,_,j,ma,_⟩ := r a ra na
    exact .inr ⟨_,_,j,ma,p.parallel_at j.rows j.left ma ax⟩

variable (g : Equivalent (KernelEdges K) (KernelEdges L))
include g

theorem shift_change (a x y : X) :
    ShiftBy (KernelEdges K) e f o a x y ↔ ShiftBy (KernelEdges L) e f o a x y := by
  have l := spine_under g p
  exact (shift_iff p).trans ((p.incidence.projective_plus p.moves a x y).symm.trans
    ((g.plus e a x y).trans ((l.incidence.projective_plus l.moves a x y).trans (shift_iff l).symm)))

variable (r : Reach K e o) (s : Reach L e o)
include r s

theorem apply_change (a x y : X) : Apply K e o a x y ↔ Apply L e o a x y := by
  have l := spine_under g p
  exact (reach_apply_iff p r).trans ((p.incidence.projective_times p.moves a x y).symm.trans
    ((g.times e a x y).trans ((l.incidence.projective_times l.moves a x y).trans
      (reach_apply_iff l s).symm)))

theorem test_change (x y a : X) : Test K e o x y a ↔ Test L e o x y a :=
  (reach_test_iff p r).trans ((g.pairing e x y a).trans (reach_test_iff (spine_under g p) s).symm)

theorem ratios_change (x y q t : X) :
    Ratios K e f o x y q t ↔ Ratios L e f o x y q t := by
  have m := apply_change p g r s
  have h (a b c : X) : ShiftedTest K e f o a b c ↔ ShiftedTest L e f o a b c :=
    exists_congr fun u => and_congr (test_change p g r s a b u) (shift_change p g e u c)
  exact exists_congr fun _ => and_congr
    (exists_congr fun _ => and_congr (h _ _ _) (exists_congr fun _ =>
      and_congr (h _ _ _) (m _ _ _))) (exists_congr fun _ => and_congr (m _ _ _)
        (exists_congr fun _ => and_congr (h _ _ _) (exists_congr fun _ =>
          and_congr (test_change p g r s _ _ _) (exists_congr fun _ => and_congr
            (m _ _ _) (and_congr (m _ _ _) (shift_change p g _ _ _)))))))

theorem leg_change (x y t : X) : Leg K e f o x y t ↔ Leg L e f o x y t :=
  exists_congr fun q => ratios_change p g r s x y q t

theorem transfer_change (x y z w : X) :
    Transfer K e f o x y z w ↔ Transfer L e f o x y z w :=
  exists_congr fun u => exists_congr fun v => exists_congr fun b =>
    and_congr (leg_change p g r s o x u) (and_congr (leg_change p g r s x y v)
      (and_congr (apply_change p g r s z u b) (apply_change p g r s b v w)))

theorem step_change (a x y : X) : Step K e f o a x y ↔ Step L e f o a x y :=
  exists_congr fun u => and_congr (apply_change p g r s a x u) (shift_change p g x u y)

theorem track_change (a z t : X) : Track K e f o a z t ↔ Track L e f o a z t := by
  have h := step_change p g r s
  constructor
  · exact fun k P init next => k P init fun i j b c prev u v =>
      next i j b c prev ((h a i b).mp u) ((h e j c).mp v)
  · exact fun k P init next => k P init fun i j b c prev u v =>
      next i j b c prev ((h a i b).mpr u) ((h e j c).mpr v)

theorem reached_change (a z t : X) : Reached K e f o a z t ↔ Reached L e f o a z t :=
  exists_congr fun i => exists_congr fun j => and_congr (track_change p g r s a i j)
    (and_congr (step_change p g r s a i z) (step_change p g r s e j t))

theorem reach_walk_change : Agree (Walk K e f o) (Walk L e f o) :=
  fun x y z => exists_congr fun a => exists_congr fun t =>
    and_congr (test_change p g r s x y a) (and_congr (reached_change p g r s a z t)
      (transfer_change p g r s e f t e))

omit g r s in
theorem walk_change (d : Frame L e f o) (g : Equivalent (KernelEdges K) (KernelEdges L))
    (r : Reach K e o) : Agree (Walk K e f o) (Walk L e f o) :=
  reach_walk_change p g r d.reach

#print axioms spine_test
#print axioms reach_test_iff
#print axioms reach_apply_iff
#print axioms shift_change
#print axioms apply_change
#print axioms test_change
#print axioms ratios_change
#print axioms leg_change
#print axioms transfer_change
#print axioms step_change
#print axioms track_change
#print axioms reached_change
#print axioms reach_walk_change
#print axioms walk_change
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational
