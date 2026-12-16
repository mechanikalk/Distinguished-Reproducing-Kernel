import TransportLift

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

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}

variable {p q r s n g : X}

/-- Split any given probe translation into two specified stages. -/
theorem tc_split (w : rw_marked Q e o f M D P) (bc : IntrinsicSum Q b c a)
    (ka : IntrinsicSum Q k a l) : ∃ j, IntrinsicSum Q k b j ∧ IntrinsicSum Q j c l := by
  have g := an_group w
  obtain ⟨j,kb⟩ := g.reversible.total k b
  obtain ⟨i,jc⟩ := g.reversible.total j c
  exact ⟨j,kb,(ag_rows w am_refl am_refl (g.assoc kb bc jc ka)).mp jc⟩

theorem tc_join (w : rw_marked Q e o f M D P) (bc : IntrinsicSum Q b c a)
    (kb : IntrinsicSum Q k b j) (jc : IntrinsicSum Q j c l) : IntrinsicSum Q k a l := by
  obtain ⟨i,ka⟩ := (an_group w).reversible.total k a
  exact (ag_rows w am_refl am_refl ((an_group w).assoc kb bc jc ka)).mpr ka

/-- Equality of the final domains follows from equality of all contacts
    at the intermediate point. -/
theorem tc_translate (w : rw_marked Q e o f M D P) (bc : IntrinsicSum Q b c a)
    (xu : td_transport Q b x u) : td_transport Q a x y ↔ td_transport Q c u y := by
  constructor
  · intro xy j l jc
    obtain ⟨k,bk⟩ := (an_group w).reversible.onto b j
    have kb := an_swap w bk
    exact (xu k j kb).symm.trans (xy k l (tc_join w bc kb jc))
  intro uy k l ka
  obtain ⟨j,kb,jc⟩ := tc_split w bc ka
  exact (xu k j kb).trans (uy j l jc)

theorem tc_blank (w : rw_marked Q e o f M D P) (xu : td_transport Q b x u) :
    Origin Q x ↔ Origin Q u := by
  constructor
  · intro ox j h
    obtain ⟨k,bk⟩ := (an_group w).reversible.onto b j
    exact ox k ((xu k j (an_swap w bk)).mpr h)
  intro ou k h
  obtain ⟨j,kb⟩ := (an_group w).reversible.total k b
  exact ou j ((xu k j kb).mp h)

/-- Two successive lifts preserve exactly the same tests as one lift
    for the sum. The reference probe l stays fixed throughout. -/
theorem tc_lift (w : rw_marked Q e o f M D P) (bc : IntrinsicSum Q b c a)
    (xu : td_transport Q b x u) (p : tf_lift Q c u y v z) (r : tf_lift Q b x u z d) :
    tf_lift Q a x y v d := by
  refine ⟨fun ox => am_trans (r.1 ox) (p.1 ((tc_blank w xu).mp ox)),?_⟩
  intro k i l xk ka
  obtain ⟨j,kb,jc⟩ := tc_split w bc ka
  exact (r.2 k j l xk kb).trans (p.2 j i l ((xu k j kb).mp xk) jc)

theorem tc_back (w : rw_marked Q e o f M D P) (bk : IntrinsicSum Q b k o)
    (xu : td_transport Q b x u) (p : tf_lift Q b x u v d) : tf_lift Q k u x d v := by
  refine ⟨fun ou => am_rev (p.1 ((tc_blank w xu).mpr ou)),?_⟩
  intro i j l ui ik
  have g := an_group w
  obtain ⟨m,jb⟩ := g.reversible.total j b
  have mi := g.assoc ik (an_swap w bk) jb (g.reversible.zero g.origin i).2
  have ji := (ag_rows w am_refl am_refl mi).mp jb
  exact (p.2 j i l ((xu j i ji).mpr ui) ji).symm

theorem tc_regular (w : rw_marked Q e o f M D P) (xu : td_transport Q b x u) :
    tf_return Q b x v d ↔ tf_lift Q b x u v d := by
  refine ⟨?_,fun p => .inl ⟨u,xu,p⟩⟩
  rintro (⟨y,xy,p⟩|⟨no,_⟩)
  · refine ⟨p.1,?_⟩
    intro k j l xk kb
    have yu := td_unique w xy xu
    exact (p.2 k j l xk kb).trans
      ⟨fun h H J m i n ji ln => (h H J m i n ji ln).trans (yu n),
       fun h H J m i n ji ln => (h H J m i n ji ln).trans (yu n).symm⟩
  exact (no ⟨u,xu⟩).elim

theorem tc_pole (no : ¬ ∃ u, td_transport Q b x u) :
    tf_return Q b x v d ↔ Origin Q d := by
  refine ⟨?_,fun od => .inr ⟨no,od⟩⟩
  rintro (⟨u,xu,_⟩|⟨_,od⟩)
  · exact (no ⟨u,xu⟩).elim
  exact od

theorem tc_inverse (w : rw_marked Q e o f M D P) (bk : IntrinsicSum Q b k o)
    (xu : td_transport Q b x u) : tf_return Q b x v d ↔ tf_return Q k u d v := by
  have ux := td_back w bk xu
  exact (tc_regular w xu).trans
    (Iff.trans ⟨tc_back w bk xu,tc_back w (an_swap w bk) ux⟩ (tc_regular w ux).symm)

theorem tc_unique (w : rw_marked Q e o f M D P)
    (p : tf_return Q b x v d) (r : tf_return Q b x v z) : SameRow Q d z := by
  rcases p with ⟨u,xu,t⟩|⟨no,od⟩
  · exact tf_unique w t ((tc_regular w xu).mp r)
  exact am_trans ((am_is_zero w).mp od) (am_rev ((am_is_zero w).mp ((tc_pole no).mp r)))

theorem tc_stationary (w : rw_marked Q e o f M D P) (x : X) :
    td_transport Q o x x := by
  intro k j kj
  have g := an_group w
  exact rw_column w.1 (g.single (g.reversible.zero g.origin k).2 kj)

theorem tc_identity (w : rw_marked Q e o f M D P) :
    tf_return Q o x v d ↔ SameRow Q d v := by
  have g := an_group w
  have p : tf_lift Q o x x v v := by
    refine ⟨fun _ => am_refl,?_⟩
    intro k j l _ kj
    have h := g.single (g.reversible.zero g.origin k).2 kj
    obtain ⟨a,vk,_⟩ := ap_total w v k
    obtain ⟨b,xl,_⟩ := ap_total w x l
    exact (tf_equal w vk xl).trans
      (tf_equal w (ap_compat w vk am_refl h am_refl) xl).symm
  exact (tc_regular w (tc_stationary w x)).trans
    ⟨fun t => tf_unique w t p,fun h => tf_shift h p⟩

/-- Fix the second lift. Its match equivalence cancels on each translated
    probe, so agreement after the first lift is both necessary and sufficient. -/
theorem tc_cancel (w : rw_marked Q e o f M D P) (bc : IntrinsicSum Q b c a)
    (xu : td_transport Q b x u) (p : tf_lift Q c u y v z) :
    tf_lift Q a x y v d ↔ tf_lift Q b x u z d := by
  refine ⟨?_,tc_lift w bc xu p⟩
  intro r
  refine ⟨fun ox => am_trans (r.1 ox) (am_rev (p.1 ((tc_blank w xu).mp ox))),?_⟩
  intro k j l xk kb
  obtain ⟨i,jc⟩ := (an_group w).reversible.total j c
  exact (r.2 k i l xk (tc_join w bc kb jc)).trans (p.2 j i l ((xu k j kb).mp xk) jc).symm

theorem tc_total (w : rw_marked Q e o f M D P) (b x v : X) :
    ∃ d, tf_return Q b x v d := by
  obtain ⟨y,h⟩ := td_sign_exists w b
  obtain ⟨a,xy,_⟩ := ap_total w x y
  obtain ⟨q,rq,ea,_⟩ := ah_sum w am_unit xy.1
  obtain ⟨z,vz⟩ := rmv_total w x y v
  obtain ⟨d,qd,_⟩ := am_total w rq z
  exact ⟨d,(tf_normal w (td_reverse w h) xy ea vz).mpr qd⟩

theorem tc_factor (w : rw_marked Q e o f M D P) (bc : IntrinsicSum Q b c a)
    (xu : td_transport Q b x u) (uy : td_transport Q c u y) :
    tf_lift Q a x y v d ↔ ∃ z, tf_lift Q c u y v z ∧ tf_lift Q b x u z d := by
  constructor
  · intro h
    obtain ⟨z,t⟩ := tc_total w c u v
    have p := (tc_regular w uy).mp t
    exact ⟨z,p,(tc_cancel w bc xu p).mp h⟩
  rintro ⟨_,p,r⟩
  exact tc_lift w bc xu p r

theorem tc_zero (w : rw_marked Q e o f M D P) (ov : Origin Q v) :
    tf_return Q b x v d ↔ Origin Q d := by
  obtain ⟨y,h⟩ := td_sign_exists w b
  obtain ⟨a,xy,_⟩ := ap_total w x y
  obtain ⟨q,rq,ea,_⟩ := ah_sum w am_unit xy.1
  have vy := ap_compat w (ap_zero w y) (am_rev ((am_is_zero w).mp ov)) am_refl am_refl
  have vz : rmv Q e o x y v o :=
    ⟨o,o,vy,am_zero_left,((an_group w).reversible.zero ov o).1⟩
  refine (tf_normal w (td_reverse w h) xy ea vz).trans ?_
  exact ⟨fun m => (am_is_zero w).mpr ((am_zero w m).mpr (.inr am_refl)),
    fun od => am_move w (am_zero_right w rq) am_refl am_refl (am_rev ((am_is_zero w).mp od))⟩

/-- With a finite intermediate chart, the composite return has precisely
    the same outputs as the two-stage return, even at a final pole. -/
theorem tc_stage (w : rw_marked Q e o f M D P) (bc : IntrinsicSum Q b c a)
    (xu : td_transport Q b x u) (p : tf_return Q c u v z) :
    tf_return Q a x v d ↔ tf_return Q b x z d := by
  rcases p with ⟨y,uy,t⟩|⟨no,oz⟩
  · have xy := (tc_translate w bc xu).mpr uy
    exact (tc_regular w xy).trans ((tc_cancel w bc xu t).trans (tc_regular w xu).symm)
  have bad : ¬ ∃ y, td_transport Q a x y :=
    fun ⟨y,xy⟩ => no ⟨y,(tc_translate w bc xu).mp xy⟩
  exact (tc_pole bad).trans (tc_zero w oz).symm

theorem tc_compose (w : rw_marked Q e o f M D P) (bc : IntrinsicSum Q b c a)
    (xu : td_transport Q b x u) :
    tf_return Q a x v d ↔ ∃ z, tf_return Q c u v z ∧ tf_return Q b x z d := by
  constructor
  · intro h
    obtain ⟨z,p⟩ := tc_total w c u v
    exact ⟨z,p,(tc_stage w bc xu p).mp h⟩
  rintro ⟨z,p,r⟩
  exact (tc_stage w bc xu p).mpr r

/-- Decoding a regular return by the opposite translation recovers the
    input row. The actual representative is immaterial. -/
theorem tc_roundtrip (w : rw_marked Q e o f M D P) (bk : IntrinsicSum Q b k o)
    (xu : td_transport Q b x u) :
    (∃ d, tf_return Q b x v d ∧ tf_return Q k u d z) ↔ SameRow Q z v :=
  (tc_compose w (an_swap w bk) (td_back w bk xu)).symm.trans (tc_identity w)

/-- At a pole every input is sent to the blank. Conversely, on a regular
    chart a nonblank input has a nonblank output by the inverse law. -/
theorem tc_singular (w : rw_marked Q e o f M D P) (kb : IntrinsicSum Q k b o)
    (nv : ¬ Origin Q v) (t : tf_return Q b x v d) : Origin Q d ↔ Q x k := by
  refine ⟨?_,fun xk => (tc_pole ((td_recover w kb).mp xk)).mp t⟩
  intro od
  rcases td_cases (x := x) w kb with xk|⟨u,xu⟩
  · exact xk
  exact (nv ((tc_zero w od).mp ((tc_inverse w (an_swap w kb) xu).mp t))).elim

theorem tc_from_rows (h : Concise.ContactInput.rows Q) :
    ∃ o, Origin Q o ∧
      (∀ b x v, ∃ d, tf_return Q b x v d ∧ ∀ z, tf_return Q b x v z → SameRow Q z d) ∧
      (∀ x v d, tf_return Q o x v d ↔ SameRow Q d v) ∧
      (∀ b c a x u v d, IntrinsicSum Q b c a → td_transport Q b x u →
        (tf_return Q a x v d ↔ ∃ z, tf_return Q c u v z ∧ tf_return Q b x z d)) ∧
      (∀ b k x u v d, IntrinsicSum Q b k o → td_transport Q b x u →
        (tf_return Q b x v d ↔ tf_return Q k u d v)) ∧
      ∀ b k x v d, IntrinsicSum Q k b o → ¬ Origin Q v → tf_return Q b x v d →
        (Origin Q d ↔ Q x k) := by
  obtain ⟨e,o,f,M,D,P,w⟩ := rw_literal.mp h
  refine ⟨o,ra_origin w,?_,fun _ _ _ => tc_identity w,
    fun _ _ _ _ _ _ _ bc xu => tc_compose w bc xu,
    fun _ _ _ _ _ _ bk xu => tc_inverse w bk xu,
    fun _ _ _ _ _ kb nv t => tc_singular w kb nv t⟩
  intro b x v
  obtain ⟨d,t⟩ := tc_total w b x v
  exact ⟨d,t,fun _ z => tc_unique w z t⟩

#print axioms tc_split
#print axioms tc_join
#print axioms tc_translate
#print axioms tc_blank
#print axioms tc_lift
#print axioms tc_back
#print axioms tc_regular
#print axioms tc_pole
#print axioms tc_inverse
#print axioms tc_unique
#print axioms tc_stationary
#print axioms tc_identity
#print axioms tc_cancel
#print axioms tc_total
#print axioms tc_factor
#print axioms tc_zero
#print axioms tc_stage
#print axioms tc_compose
#print axioms tc_roundtrip
#print axioms tc_singular
#print axioms tc_from_rows
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
