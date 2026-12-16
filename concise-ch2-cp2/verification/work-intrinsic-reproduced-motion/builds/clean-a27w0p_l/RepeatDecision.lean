import RepeatLaw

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

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l j' q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace Repeat
open EdgeTest hiding Reports
open Driven
open ActionFrame (Active Focus Branches finite_branches single active_frame local_return of_function again twin_step)
open SymReturn
open ExtensionTest
open OrbitTest
open SymmetryTest
open RankTest
open MotionTest
open ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

variable {F : X → X → X}

open RealAxis

/- Each reciprocal lies in the ball at the origin whose squared
   tolerance is that reciprocal. Indeed x² + (j x) x = x. -/
theorem reciprocal_ball (p : Spine Q e f o) (m : Mobile Q e f i)
    (mj : Mark Q e j) (rad : Radius Q e j x) : Ball Q e x o x := by
  have px := radius_positive m mj rad
  have rx := pos_axis m px
  obtain ⟨_,step,inv⟩ := rad
  obtain ⟨_,jx⟩ := p.product mj.radial rx
  have sum := p.right_dist ((m.panel.plus_iff _ _ _).mp step) jx
    (p.unit_left rx) ((m.panel.inverse_iff _ _).mp inv)
  obtain ⟨_,xx⟩ := p.product rx rx
  obtain ⟨_,w⟩ := p.product (product_axis jx) rx
  have rem := norm_prod m.panel (norm_prod m.panel (pos_mark_rep m mj) (pos_rep m px) jx)
    (pos_rep m px) w
  have ops := m.panel.moves
  apply ball_from m (ops.commute p.origin (ops.plus_zero rx p.origin))
  exact ⟨_,_,⟨_,sr_fixed m (.inr (.inl px)),xx⟩,rem,
    ops.commute p.origin (p.right_dist sum w xx (p.unit_left rx))⟩

theorem code_radius (h : Basis.Basic Q e f i) (m : Mobile Q e f i)
    {n : Nat} (nj : Numeral Q e f n j)
    (enc : PointEncoded Q e f i ⟨1,0,n⟩ x) : Radius Q e j x := by
  obtain ⟨a,ra,_⟩ := radius_exists m ((Basis.mark_iff_numeral h _).mpr ⟨_,nj⟩)
  obtain ⟨k,inc,inv⟩ := ra
  have nk : Numeral Q e f n.succ k := ⟨_,nj,(m.panel.plus_iff _ _ _).mp inc⟩
  have code := Basis.Encoding.reciprocal h nk ((m.panel.inverse_iff _ _).mp inv)
  have eq := Basis.view_single h (Basis.sound h enc) (Basis.sound h code)
  exact ⟨k,inc,eq.symm ▸ inv⟩

theorem code_ball (h : Basis.Basic Q e f i) (p : Spine Q e f o) (m : Mobile Q e f i)
    {n l : Nat} (nj : Numeral Q e f n j) (ra : Radius Q e j a) (le : n ≤ l)
    (enc : PointEncoded Q e f i ⟨1,0,l⟩ x) : Ball Q e x o a := by
  obtain ⟨k,nk⟩ := h.number l
  have rx := code_radius h m nk enc
  have mk := (Basis.mark_iff_numeral h _).mpr ⟨_,nk⟩
  exact radius_shrink m ((Basis.mark_iff_numeral h _).mpr ⟨_,nj⟩) mk
    ((Basis.later_iff h nj nk).mpr le) ra rx (reciprocal_ball p m mk rx)

/- Freeze the reciprocal code at the first true bit. Only the two
   tested samples are drawn, with no choice function into the plane. -/
theorem frozen_fast (h : Basis.Basic Q e f i) (p : Spine Q e f o) (anc : Anchor Q e)
    (m : Mobile Q e f i) (bits : Nat → Bool)
    (idx : Flow.Indexed Q e f i (fun n => ⟨1,0,refined (stopAt bits n)⟩) U) :
    FastGraph Q e U := by
  intro j l r mj ml mr jl jr x y vx vy k step
  obtain ⟨n,nj⟩ := (Basis.mark_iff_numeral h _).mp mj
  obtain ⟨l',nl⟩ := (Basis.mark_iff_numeral h _).mp ml
  obtain ⟨r',nr⟩ := (Basis.mark_iff_numeral h _).mp mr
  have le := (Basis.later_iff h nj nl).mp jl
  have ge := (Basis.later_iff h nj nr).mp jr
  have enc {n : Nat} {u v : X} (nu : Numeral Q e f n u) (uv : U u v) :
      PointEncoded Q e f i ⟨1,0,refined (stopAt bits n)⟩ v := (idx nu v).mp uv
  have signed {n : Nat} {u v : X} (nu : Numeral Q e f n u) (uv : U u v) :
      Continuity.SignedRatio Q e v := by
    obtain ⟨_,t⟩ := h.number (refined (stopAt bits n))
    exact .inr (.inl (radius_positive m ((Basis.mark_iff_numeral h _).mpr ⟨_,t⟩)
      (code_radius h m t (enc nu uv))))
  have nk : Numeral Q e f n.succ k := ⟨j,nj,(m.panel.plus_iff _ _ _).mp step⟩
  obtain ⟨a,⟨k',next,inv⟩,pa⟩ := radius_exists m mj
  have eq := m.panel.moves.single p.origin ((m.panel.plus_iff _ _ _).mp next)
    ((m.panel.plus_iff _ _ _).mp step)
  subst k'
  have ka := (m.panel.inverse_iff _ _).mp inv
  obtain ⟨_,_,mn,ph,ha,ih⟩ := double_mark h p m nk pa ka
  apply gap_speed h p anc m (signed nl vx) (signed nr vy) ph ha ka
  have cx := enc nl vx
  have cy := enc nr vy
  rcases stop_cases bits n with free|yes
  · obtain ⟨_,_,pn,pq,qh,iq⟩ := double_mark h p m mn ph ih
    obtain ⟨_,_,rn,prr,rq,ir⟩ := double_mark h p m pn pq iq
    obtain ⟨_,_,sn,ps,sr,is'⟩ := double_mark h p m rn prr ir
    obtain ⟨l₀,t,tn,pt,ts,it⟩ := double_mark h p m sn ps is'
    change Numeral Q e f (refined n).succ l₀ at tn
    obtain ⟨w,nw,wl⟩ := tn
    have rt : Radius Q e w t :=
      ⟨_,(m.panel.plus_iff _ _ _).mpr wl,(m.panel.inverse_iff _ _).mpr it⟩
    have dx := code_ball h p m nw rt (refined_mono (stop_lower free le)) cx
    have dy := code_ball h p m nw rt (refined_mono (stop_lower free ge)) cy
    have xy := ball_join m (sr_axis m (signed nr vy)) pt ts sr dx (ball_reverse m pt dy)
    exact radius_extend m (pos_rep m pq) qh (radius_extend m (pos_rep m prr) rq xy)
  rw [stop_fixed yes le] at cx
  rw [stop_fixed yes ge] at cy
  exact .inl (Basis.view_single h (Basis.sound h cx) (Basis.sound h cy))

#print axioms reciprocal_ball
#print axioms code_radius
#print axioms code_ball
#print axioms frozen_fast

/- The unfrozen reciprocals approach the origin. A positive bit instead
   gives a constant tail whose value cannot be the origin. -/
theorem frozen_zero (h : Basis.Basic Q e f i) (p : Spine Q e f o) (m : Mobile Q e f i)
    (bits : Nat → Bool)
    (idx : Flow.Indexed Q e f i (fun n => ⟨1,0,refined (stopAt bits n)⟩) U)
    (samples : Readings.Samples Q e U) (fast : FastGraph Q e U)
    (unique : ∀ y, Intersects Q e U y → y=x) :
    Origin Q x ↔ ∀ n, bits n=false := by
  have enc {n : Nat} {u v : X} (nu : Numeral Q e f n u) (uv : U u v) :
      PointEncoded Q e f i ⟨1,0,refined (stopAt bits n)⟩ v := (idx nu v).mp uv
  constructor
  · intro zero n
    cases bit : bits n with
    | false => rfl
    | true =>
      have yes : bits (stopAt bits n) = true := (stop_cases bits n).elim
        (fun eq => (congrArg bits eq).trans bit) id
      obtain ⟨j,nj⟩ := h.number n
      have mj := (Basis.mark_iff_numeral h _).mpr ⟨_,nj⟩
      obtain ⟨v,val⟩ := samples j mj
      have cv := enc nj val
      have ev : End Q e U v := by
        intro _ _
        refine ⟨j,mj,?_⟩
        intro k mk jk u hu
        obtain ⟨l,nk⟩ := (Basis.mark_iff_numeral h _).mp mk
        have cu := enc nk hu
        rw [stop_fixed yes ((Basis.later_iff h nj nk).mp jk)] at cu
        exact .inl (Basis.view_single h (Basis.sound h cu) (Basis.sound h cv))
      have eq := unique v (samples_intersection m samples fast ev)
      obtain ⟨_,nw⟩ := h.number (refined (stopAt bits n))
      have pv := radius_positive m ((Basis.mark_iff_numeral h _).mpr ⟨_,nw⟩)
        (code_radius h m nw cv)
      exact False.elim (pos_nonzero m pv (eq.symm ▸ zero))
  intro all
  have eo : End Q e U o := by
    intro t ht
    obtain ⟨j,a,mj,ra,inside⟩ := radius_cofinal m ht
    obtain ⟨n,nj⟩ := (Basis.mark_iff_numeral h _).mp mj
    refine ⟨j,mj,?_⟩
    intro k mk jk u hu
    obtain ⟨l,nk⟩ := (Basis.mark_iff_numeral h _).mp mk
    have free := (stop_cases bits l).resolve_right
      (fun yes => Bool.noConfusion ((all _).symm.trans yes))
    have cu := enc nk hu
    rw [free] at cu
    exact inside (code_ball h p m nj ra
      (Nat.le_trans ((Basis.later_iff h nj nk).mp jk) (refined_le l)) cu)
  exact unique o (samples_intersection m samples fast eo) ▸ p.origin

theorem obstruction (p : Law K e f o) (bits : Nat → Bool) :
    (∀ n, bits n=false) ∨ ¬ (∀ n, bits n=false) := by
  obtain ⟨r,h,_⟩ := (Repeat.criterion K).mp p
  have d := r.source.diagonal.tests
  have g := d.1.geometry.spine
  have l := flag_lift g
  have df := flag_tests d
  have m := twin_mobile df (flag_twin d)
  obtain ⟨_,s⟩ := has_script h
  obtain ⟨⟨j,gj,_⟩,_,_⟩ := Driven.script_lift d s
  have turn := (generator_iff m).mp gj
  have geom := df.1.geometry
  have b : Basis.Basic (FlagPlane (Links K) e f) (east g) (north g) j :=
    ⟨turn.panel,turn.panel.no_return (Polar.clean geom.spine geom.anchor),turn.turn⟩
  have mobile := on_turn m turn
  obtain ⟨V,pr,ind⟩ := Basis.trace_of_stream b (fun n => ⟨1,0,refined (stopAt bits n)⟩)
  have fast := frozen_fast b geom.spine geom.anchor mobile bits ind
  obtain ⟨U,sc,eq⟩ := Driven.script_down d gj pr fast
  obtain ⟨z,hz,_⟩ := hits p sc
  obtain ⟨u,rfl⟩ := l.onto z
  have sep := (unit_alone_iff d).mp ((germ_iff r).mp (Repeat.regular r h))
  have hu := Common.flag_hit df m sep gj pr fast ((eq u).mpr hz)
  have test := frozen_zero b geom.spine mobile bits ind
    (Readings.printed_samples b pr) fast hu.2
  exact (geom.spine.split hu.1).imp test.mp (fun no all => no (test.mpr all))

#print axioms frozen_zero
#print axioms obstruction

end Repeat
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
