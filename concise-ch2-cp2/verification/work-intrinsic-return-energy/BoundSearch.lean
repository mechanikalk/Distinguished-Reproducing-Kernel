import SearchMark
/-! Boolean search through a printed script supplies a witnessed bound.
    No choice of point representatives for the whole script is needed. -/

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
open ContactsTest Fibres MotionTest ExtensionTest
open Flow (Positive Ball)
open PencilMoves (zero_axis)
open NativeIncidencePlane (Numeral)

variable {X : Type} {Q U : X → X → Prop} {K : X → X → X → Prop}
variable {e f o i x k u r h a b t : X}

/-- The test of ExtensionTest.threshold needs only a sample
    and a hit at the indicated mark, available directly on flags. -/
theorem sampled_threshold (h : Basis.Basic Q e f i) (p : Spine Q e f o)
    (anc : Anchor Q e) (m : Mobile Q e f i) (prg : Flow.Printed Q e i U)
    (samples : Readings.Samples Q e U) (hit : Intersects Q e U x)
    {C : Nat → GaussianCode} (ind : Flow.Indexed Q e f i C U)
    {n : Nat} (num : Numeral Q e f n k) (rad : Radius Q e k a) :
    let check := PointNear Q e f (C (refined n)) ⟨0,0,0⟩ n
    (check → ∃ u v, Ball Q e o u a ∧ Ball Q e u v a ∧ Ball Q e v x a) ∧
    (¬check → ∃ b, Positive Q e b ∧ ¬Bound Q e f x b) := by
  intro check
  have mk := (Basis.mark_iff_numeral h _).mpr ⟨_,num⟩
  have pa := radius_positive m mk rad
  obtain ⟨j,step,inv⟩ := rad
  have nj : Numeral Q e f n.succ j := ⟨k,num,(m.panel.plus_iff _ _ _).mp step⟩
  obtain ⟨_,_,mn,ph,ha,ih⟩ := double_mark h p m nj pa ((m.panel.inverse_iff _ _).mp inv)
  obtain ⟨_,_,pn,pq,qh,iq⟩ := double_mark h p m mn ph ih
  obtain ⟨_,_,rn,pr,rq,ir⟩ := double_mark h p m pn pq iq
  obtain ⟨_,_,sn,ps,sr,is'⟩ := double_mark h p m rn pr ir
  obtain ⟨l,t,tn,pt,ts,it⟩ := double_mark h p m sn ps is'
  change Numeral Q e f (refined n).succ l at tn
  obtain ⟨w,nw,wl⟩ := tn
  have mw := (Basis.mark_iff_numeral h _).mpr ⟨_,nw⟩
  have rt : Radius Q e w t :=
    ⟨_,(m.panel.plus_iff _ _ _).mpr wl,(m.panel.inverse_iff _ _).mpr it⟩
  obtain ⟨u,wu⟩ := samples w mw
  obtain ⟨b,v,rb,uv,vx⟩ := hit w mw u wu
  obtain rfl := radius_unique m mw rt rb
  have chk : check ↔ Flow.Near Q e u o j :=
    Basis.view_near h (Basis.sound h ((ind nw _).mp wu))
      (Basis.sound h (Basis.Encoding.zero h p.origin)) nj
  constructor
  · intro small
    have widen {y z : X} (a₁ : Ball Q e y z t) : Ball Q e y z a :=
      radius_extend m (pos_rep m ph) ha (radius_extend m (pos_rep m pq) qh
        (radius_extend m (pos_rep m pr) rq (radius_extend m (pos_rep m ps) sr
          (radius_extend m (pos_rep m pt) ts a₁))))
    exact ⟨u,v,ball_reverse m pa (radius_near m mk step inv (chk.mp small)),widen uv,widen vx⟩
  intro large
  refine ⟨_,pt,fun bx => large (chk.mpr ?_)⟩
  obtain ⟨_,_,_,_,out⟩ := prg
  obtain ⟨_,_,val⟩ := (out w u).mp wu
  have pair := site_ratio_pair m h.turning (site_iff_expr.mpr ⟨_,val⟩)
  exact near_zero h p anc m pair (sixteen_step m pt ts sr rq qh bx uv vx)
    ph ha ((m.panel.inverse_iff _ _).mp inv)

/-- Markov's principle for Boolean streams suffices to locate a
    positive bound that the reported nonzero endpoint exceeds. -/
theorem outside_of_search (h : Basis.Basic Q e f i) (p : Spine Q e f o)
    (anc : Anchor Q e) (m : Mobile Q e f i) (sep : Continuity.Separated Q e f)
    (prg : Flow.Printed Q e i U) (samples : Readings.Samples Q e U)
    (hit : Intersects Q e U x) (live : ¬ Origin Q x)
    (mp : ∀ bits : Nat → Bool, ¬ ¬ (∃ n, bits n=true) → ∃ n, bits n=true) :
    ∃ b, Positive Q e b ∧ ¬ Bound Q e f x b := by
  obtain ⟨C,ind⟩ := Basis.stream_of_trace h prg
  obtain ⟨bits,test⟩ := decidable_thresholds h (fun n => C (refined n))
  have yes : ¬ ¬ (∃ n, bits n=true) := by
    intro never
    apply live
    apply sep
    intro b pb
    obtain ⟨_,pt,chain⟩ := close_three m pb
    obtain ⟨k,a,mk,rad,inside⟩ := radius_cofinal m pt
    obtain ⟨n,num⟩ := (Basis.mark_iff_numeral h _).mp mk
    cases v : bits n with
    | true => exact False.elim (never ⟨_,v⟩)
    | false =>
      obtain ⟨_,_,ou,uv,vx⟩ :=
        (sampled_threshold h p anc m prg samples hit ind num rad).1 ((test n).mp v)
      exact (still_ball m p.origin pb).mp
        (chain (zero_axis p.origin) (inside ou) (inside uv) (inside vx))
  obtain ⟨n,v⟩ := mp bits yes
  obtain ⟨_,num⟩ := h.number n
  obtain ⟨_,rad,_⟩ := radius_exists m ((Basis.mark_iff_numeral h _).mpr ⟨_,num⟩)
  exact (sampled_threshold h p anc m prg samples hit ind num rad).2 fun u =>
    Bool.noConfusion (v.symm.trans ((test n).mpr u))

theorem finite_of_search (d : DualTests Q e f o) (m : Mobile Q e f i)
    (sep : Continuity.Separated Q e f)
    (mp : ∀ bits : Nat → Bool, ¬ ¬ (∃ n, bits n=true) → ∃ n, bits n=true)
    (rx : Radial Q e x)
    (see : ∀ y, Radial Q e y → Q x y →
      ∃ j V, Generator Q e j ∧ Flow.Printed Q e j V ∧ Flow.FastGraph Q e V ∧
        (Intersects Q e V x ∨ Intersects Q e V y)) :
    Continuity.Finite Q e f x := by
  have p := d.1.geometry.spine
  have anc := d.1.geometry.anchor
  rcases p.split rx with z|nz
  · exact ⟨_,pos_unit m,bound_zero m z (pos_unit m)⟩
  obtain ⟨_,nx⟩ := Basis.norm_axis m.panel rx
  obtain ⟨y,_,edge,ny,inv⟩ := norm_reciprocal_edge p anc m nx nz
  obtain ⟨j,V,gj,prg,fast,hit⟩ := see y (norm_input ny) edge
  have turn := (generator_iff m).mp gj
  have basic : Basis.Basic Q e f j :=
    ⟨turn.panel,turn.panel.no_return (Polar.clean p anc),turn.turn⟩
  have samples := Readings.printed_samples basic prg
  have mt := on_turn m turn
  rcases hit with hx|hy
  · exact param_finite mt turn (.inl ⟨prg,fast,Common.script_end m samples fast hx⟩) samples
  have lim := Common.script_end m samples fast hy
  obtain ⟨_,pa,out⟩ := outside_of_search basic p anc mt sep prg samples hy
    (fun zero => zero x (p.symmetric edge)) mp
  obtain ⟨_,p4,r8⟩ := pos_half m pa
  obtain ⟨_,p2,r4⟩ := pos_half m p4
  obtain ⟨_,pr,r2⟩ := pos_half m p2
  rcases sample_scale p anc mt turn prg samples lim ny pr r2 r4 r8 with small|large
  · exact False.elim (out (bound_of_norm_le p anc ny small))
  obtain ⟨_,pq,rq⟩ := pos_div m pr (pos_unit m)
  have c : Abelian Q e f := fun {_ _ _} => m.panel.drawing_comm
  have le := norm_reverse_inverse p c (norm_represented p anc (pos_rep m pq))
    (norm_represented p anc ⟨_,nx⟩) (c rq) inv large
  exact ⟨_,pq,bound_of_norm_le p anc nx le⟩

theorem bound_of_markov (law : Repeat.Law K e f o)
    (mp : ∀ bits : Nat → Bool, ¬ ¬ (∃ n, bits n=true) → ∃ n, bits n=true)
    (sx : SquareValue (Links K) e f x) :
    ∃ n, Mark (Links K) e n ∧ NormBelow (Links K) e f x n := by
  obtain ⟨r,h,_⟩ := (Repeat.criterion K).mp law
  have d := r.source.diagonal.tests
  have p := d.1.geometry.spine
  have sep := (unit_alone_iff d).mp ((germ_iff r).mp (Repeat.regular r h))
  have ft := flag_tests d
  have m := twin_mobile ft (flag_twin d)
  have ax := (flag_lift p).radial_iff (k:=east p) (.inl rfl)
  obtain ⟨w,rw,get⟩ := OrbitTest.cone_witness d sx
  apply (mark_bound_iff_ratio d).mpr
  apply get
  refine finite_of_search ft m sep mp rw ?_
  · intro y ry edge
    obtain ⟨U,z,sc,hit,rz,view⟩ := Binary.observe_axis r h w.point ((ax w).mp rw)
      (fun eq => p.origin y.point (eq ▸ (show Links K w.point y.point from edge)))
    obtain ⟨⟨j,gj,prg⟩,fast,iff⟩ := Driven.script_lift d sc
    refine ⟨j,_,gj,prg,fast,?_⟩
    rcases view with eq|zw
    · exact .inl ((iff w).mpr (eq ▸ hit))
    have eq := print_neighbour p rz ((ax y).mp ry) zw (p.symmetric edge)
    exact .inr ((iff y).mpr (eq ▸ hit))

theorem bound_iff_markov (law : Repeat.Law K e f o) :
    (∀ x, SquareValue (Links K) e f x →
      ∃ n, Mark (Links K) e n ∧ NormBelow (Links K) e f x n) ↔
    ∀ bits : Nat → Bool, ¬ ¬ (∃ n, bits n=true) → ∃ n, bits n=true := by
  refine ⟨?_,fun mp _ => bound_of_markov law mp⟩
  intro bound bits live
  rcases search_of_bound law bound bits with all|found
  · exact False.elim (live fun ⟨n,h⟩ => Bool.noConfusion ((all n).symm.trans h))
  exact found

theorem bound_iff_search (law : Repeat.Law K e f o) :
    (∀ x, SquareValue (Links K) e f x →
      ∃ n, Mark (Links K) e n ∧ NormBelow (Links K) e f x n) ↔
    ∀ bits : Nat → Bool, (∀ n, bits n=false) ∨ ∃ n, bits n=true := by
  refine ⟨search_of_bound law,?_⟩
  intro lpo
  apply (bound_iff_markov law).mpr
  intro bits live
  rcases lpo bits with all|found
  · exact False.elim (live fun ⟨n,h⟩ => Bool.noConfusion ((all n).symm.trans h))
  exact found

#print axioms sampled_threshold
#print axioms outside_of_search
#print axioms finite_of_search
#print axioms bound_of_markov
#print axioms bound_iff_markov
#print axioms bound_iff_search
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release
