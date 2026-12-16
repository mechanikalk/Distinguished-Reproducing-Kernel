import ReturnPureBack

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

variable {L : X → X → X → Prop}
variable {s n g : X}

variable {A B : X → X → X → X → Prop} {r q : X}

/-- The relation commutes, on incidence rows, with every label motion
    preserving the actual pairing. It need not be a motion itself. -/
def mg_central (Q : X → X → Prop) (e : X) (M : X → X → Prop) :=
  ∀ D, Transport (Projective.pairing Q e) D →
    ∀ {x u v a b}, M x u → D x v → D u a → M v b → SameRow Q a b

/-- Require homogeneity only for the images of the marked point
    and its scalar multiples. No coordinate decomposition is assumed. -/
def mg_central_line (Q : X → X → Prop) (e : X) (M : X → X → Prop) :=
  ∀ {a x y}, M e a → Radial Q e x → M x y → ProjectiveScale Q e x a y

def mg_central_involutive (Q M : X → X → Prop) :=
  ∀ {x y z}, M x y → M y z → SameRow Q z x

/-- A pairing isometry carrying any requested point onto the chosen
    line. The original bridge need not preserve the scalar pairing. -/
theorem mg_central_move (s : Start Q e f o) (x : X) :
    ∃ D y, Transport (Projective.pairing Q e) D ∧ D x y ∧ Radial Q e y := by
  have p := s.1.spine
  obtain ⟨_,t,d,xt,rt⟩ := p.orbits.transitive x
  obtain ⟨u,eu⟩ := d.right e
  obtain ⟨v,fv⟩ := d.right f
  obtain ⟨a,ra,xu,_⟩ := pair_value p x u
  have xv := silent_pair p (silent_bridge d.flip xt fv
    (fun k r hit => p.origin _ (((p.low t).mp rt k r).mpr hit)))
  obtain ⟨uu,vv,uv⟩ := axes_norm p d.flip eu fv s.from_contact
  exact ⟨_,a,pure_change s uu vv uv,⟨a,o,xu,xv,p.row_zero ra⟩,ra⟩

/-- The actual transverse reflection forces the image of each
    point on the fixed line to lie on that same line. -/
theorem mg_central_axis (p : Spine Q e f o) (c : mg_central Q e M)
    (r : Radial Q e x) (m : M x y) : Radial Q e y := by
  obtain ⟨D,d,fix,line⟩ := axis_reflection p
  obtain ⟨u,yu⟩ := d.1 y
  exact line y u yu (c D ((probe_symmetry_iff p).mp d) m (fix x r) yu m)

/-- Commutation relates every value to one value on the marked line. -/
theorem mg_central_scale (s : Start Q e f o) (all : ∀ x, ∃ y, M x y)
    (c : mg_central Q e M) (l : mg_central_line Q e M) (ea : M e a)
    (m : M x y) : ProjectiveScale Q e a x y := by
  have p := s.1.spine
  have ra := mg_central_axis p c (.inl rfl) ea
  obtain ⟨D,t,d,xt,rt⟩ := mg_central_move s x
  obtain ⟨u,yu⟩ := d.1 y
  obtain ⟨b,tb⟩ := all t
  have sc := ev_scaled_axis p (cx_ab s (scaled_value p ra (l ea rt tb)))
  have row := c D d m xt yu tb
  exact ev_pull_scale p (ev_inverse_pull ((probe_symmetry_iff p).mpr d)) xt yu
    (pj_row sc (fun k => (row k).symm))

theorem mg_central_line_of_pull (p : Spine Q e f o) (m : ev_pull Q M) :
    mg_central_line Q e M :=
  fun a r b => ev_pull_scale p m a b (ev_scaled_axis p (p.unit_right r))

/-- Every total relation acting by a scalar has a probe pullback.
    In particular its outputs are unique up to row equivalence. -/
theorem mg_central_pull (s : Start Q e f o) (all : ∀ x, ∃ y, M x y)
    (ra : Radial Q e a) (sc : ∀ {x y}, M x y → ProjectiveScale Q e a x y) :
    ev_pull Q M := by
  have p := s.1.spine
  refine ⟨all,?_⟩
  intro k
  obtain ⟨_,adj⟩ := adjoint_exists p ra
  obtain ⟨j,sj⟩ := scale_full p adj.1 k
  refine ⟨j,?_⟩
  intro x y xy
  obtain ⟨_,r,h,_⟩ := pair_value p x k
  obtain ⟨_,i⟩ := p.product ra r
  exact (probe_equal p (ev_scale_right p sj (adj.reverse p) h (cx_ab s i))
    (scale_pairing_left p (sc xy) h i)).mpr rfl

theorem mg_central_of_scale (p : Spine Q e f o)
    (sc : ∀ {x y}, M x y → ProjectiveScale Q e a x y) : mg_central Q e M := by
  intro D d x u v i j xu xv ui vj
  have m := (probe_symmetry_iff p).mpr d
  have pull : ev_pull Q D := by
    refine ⟨m.1,?_⟩
    intro k
    obtain ⟨l,h⟩ := m.2.1 k
    exact ⟨l,fun r => m.2.2 r h⟩
  exact pj_same p (ev_pull_scale p pull xv ui (sc xu)) (sc vj)

/-- The homogeneity test on a single line is equivalent, under
    commutation and totality, to pulling back every probe. -/
theorem mg_central_homogeneous (s : Start Q e f o) (all : ∀ x, ∃ y, M x y)
    (c : mg_central Q e M) : mg_central_line Q e M ↔ ev_pull Q M := by
  refine ⟨?_,mg_central_line_of_pull s.1.spine⟩
  intro l
  obtain ⟨a,ea⟩ := all e
  exact mg_central_pull s all (mg_central_axis s.1.spine c (.inl rfl) ea)
    (fun m => mg_central_scale s all c l ea m)

/-- The centralizer among total homogeneous relations consists exactly
    of the scalar actions, up to equivalence of the output rows. -/
theorem mg_central_iff (s : Start Q e f o) (all : ∀ x, ∃ y, M x y) :
    mg_central Q e M ∧ mg_central_line Q e M ↔
    ∃ a, Radial Q e a ∧ ∀ {x y}, M x y → ProjectiveScale Q e a x y := by
  constructor
  · rintro ⟨c,l⟩
    obtain ⟨a,ea⟩ := all e
    exact ⟨a,mg_central_axis s.1.spine c (.inl rfl) ea,
      fun m => mg_central_scale s all c l ea m⟩
  rintro ⟨_,r,sc⟩
  exact ⟨mg_central_of_scale s.1.spine sc,
    mg_central_line_of_pull s.1.spine (mg_central_pull s all r sc)⟩

/-- The unit image is the unique scalar and the graph becomes the
    full scalar graph upon saturating the outputs by row equivalence. -/
theorem mg_central_graph (s : Start Q e f o) (all : ∀ x, ∃ y, M x y)
    (c : mg_central Q e M) (l : mg_central_line Q e M) (ea : M e a) :
    (∀ b, M e b → b=a) ∧ ∀ x y,
      (∃ z, M x z ∧ SameRow Q z y) ↔ ProjectiveScale Q e a x y := by
  have p := s.1.spine
  have sc {x y} (m : M x y) := mg_central_scale s all c l ea m
  refine ⟨fun _ m => p.axis (mg_central_axis p c (.inl rfl) ea)
    (pj_same p (sc m) (sc ea)),?_⟩
  intro x y
  constructor
  · rintro ⟨_,m,row⟩
    exact pj_row (sc m) row
  intro h
  obtain ⟨z,m⟩ := all x
  exact ⟨z,m,pj_same p (sc m) h⟩

theorem mg_central_one (Q : X → X → Prop) (e x : X) : ProjectiveScale Q e e x x :=
  ⟨.inl rfl,Eq,x,identity_dilation Q,rfl,rfl,fun _ => Iff.rfl⟩

/-- Squaring an arbitrary total homogeneous central relation is
    equivalent to squaring the single scalar read at the reference. -/
theorem mg_central_square (s : Start Q e f o) (all : ∀ x, ∃ y, M x y)
    (c : mg_central Q e M) (l : mg_central_line Q e M) (ea : M e a) :
    mg_central_involutive Q M ↔ Times Q e f a a e := by
  have p := s.1.spine
  have sc {x y} (m : M x y) := mg_central_scale s all c l ea m
  constructor
  · intro h
    obtain ⟨b,ab⟩ := all a
    have ae := mg_central_axis p c (.inl rfl) ea
    exact scaled_value p ae (pj_row (sc ab) (h ea ab))
  intro sq x y z m n
  exact pj_same p (pj_compose p (sc m) (sc n) sq) (mg_central_one Q e x)

/-- This equivalence leaves the square condition explicit. -/
theorem mg_central_classify (s : Start Q e f o) :
    ev_pull Q M ∧ mg_central Q e M ∧ mg_central_involutive Q M ↔
    (∀ x, ∃ y, M x y) ∧ ∃ a, Times Q e f a a e ∧
      ∀ {x y}, M x y → ProjectiveScale Q e a x y := by
  have p := s.1.spine
  constructor
  · rintro ⟨m,c,i⟩
    obtain ⟨a,ea⟩ := m.1 e
    have l : mg_central_line Q e M := mg_central_line_of_pull p m
    exact ⟨m.1,a,(mg_central_square s m.1 c l ea).mp i,
      fun h => mg_central_scale s m.1 c l ea h⟩
  rintro ⟨all,a,sq,sc⟩
  exact ⟨mg_central_pull s all (product_axes sq).1 sc,mg_central_of_scale p sc,
    fun h k => pj_same p (pj_compose p (sc h) (sc k) sq) (mg_central_one Q e _)⟩

/-- Keep the norm-one shell and reverse every other shell. This action
    is defined by the pairing and needs no ordering on scalars. -/
def mg_central_switch (Q : X → X → Prop) (e o x y : X) :=
  (Projective.pairing Q e x x e ∧ SameRow Q x y) ∨
  (¬ Projective.pairing Q e x x e ∧ IntrinsicSum Q x y o)

theorem mg_central_switch_total (p : Spine Q e f o) (x : X) :
    ∃ y, mg_central_switch Q e o x y := by
  obtain ⟨a,ra,w,_⟩ := pair_value p x x
  rcases Relational.axis_decision p ra (.inl rfl) with eq|ne
  · exact ⟨x,.inl ⟨eq ▸ w,fun _ => Iff.rfl⟩⟩
  obtain ⟨y,neg⟩ := (negate_bridge p).left x
  exact ⟨y,.inr ⟨fun h => ne (pair_unique p w h),neg⟩⟩

theorem mg_central_switch_norm (p : Spine Q e f o) (m : mg_central_switch Q e o x y) :
    ∀ a, Projective.pairing Q e x x a ↔ Projective.pairing Q e y y a := by
  rcases m with ⟨_,r⟩|⟨_,neg⟩
  · have t : SameRow Q y x := fun k => (r k).symm
    exact fun _ => ⟨pure_act_pair p r r,pure_act_pair p t t⟩
  exact negate_pairing p neg neg

theorem mg_central_switch_reverse (p : Spine Q e f o) (m : mg_central_switch Q e o x y) :
    mg_central_switch Q e o y x := by
  have eq := mg_central_switch_norm p m e
  exact m.imp (fun h => ⟨eq.mp h.1,fun k => (h.2 k).symm⟩)
    (fun h => ⟨fun z => h.1 (eq.mpr z),negate_reverse p h.2⟩)

theorem mg_central_switch_single (p : Spine Q e f o)
    (m : mg_central_switch Q e o x y) (n : mg_central_switch Q e o x z) :
    SameRow Q y z := by
  rcases m with ⟨h,r⟩|⟨h,t⟩
  · have k := n.resolve_right (fun h' => h'.1 h)
    exact fun j => (r j).symm.trans (k.2 j)
  exact (negate_bridge p).same_row t (n.resolve_left (fun h' => h h'.1)).2

theorem mg_central_switch_commutes (s : Start Q e f o) :
    mg_central Q e (mg_central_switch Q e o) := by
  have p := s.1.spine
  intro D d x u v a b m xv ua n
  have g := ix_pair_bridge s d
  have test := d.2.2 xv xv e
  apply mg_central_switch_single p _ n
  rcases m with ⟨h,r⟩|⟨h,t⟩
  · refine .inl ⟨test.mp h,?_⟩
    intro k
    obtain ⟨l,w⟩ := g.right k
    exact (g.edge xv w).symm.trans ((r l).trans (g.edge ua w))
  have pr := (probe_symmetry_iff p).mpr d
  have pull : ev_pull Q D := by
    refine ⟨pr.1,?_⟩
    intro k
    obtain ⟨l,w⟩ := pr.2.1 k
    exact ⟨l,fun h => pr.2.2 h w⟩
  exact .inr ⟨fun k => h (test.mpr k),ev_pull_add p pull xv ua (p.bridge_pin g) t⟩

/-- The point with both coordinates equal to the unit has norm
    one plus one. It moves, whereas the unit is fixed. -/
theorem mg_central_switch_moves (p : Spine Q e f o) :
    mg_central_switch Q e o e e ∧ ∃ x y, Grid Q e f e e x ∧
      mg_central_switch Q e o x y ∧ ¬ SameRow Q x y := by
  have re : Radial Q e e := .inl rfl
  have ee := (slot_axes p (p.row_zero re)).1
  obtain ⟨x,g⟩ := p.incidence.make p.moves re re
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨t,plus⟩ := ops.sum_exists p.origin re re
  have un := p.unit_left re
  have xx := pair_grid p g g (adjoint_unit p) (adjoint_unit p) un un plus
  have ne : ¬ Projective.pairing Q e x x e := by
    intro u
    have neg : Plus Q e f e e e := pair_unique p xx u ▸ plus
    exact p.unit ((ops.cancel p.origin neg (ops.plus_zero re p.origin)).symm ▸ p.origin)
  obtain ⟨y,neg⟩ := (negate_bridge p).left x
  refine ⟨.inl ⟨ee,fun _ => Iff.rfl⟩,x,y,g,.inr ⟨ne,neg⟩,?_⟩
  intro row
  obtain ⟨_,_,gy⟩ := p.cover y
  obtain ⟨rfl,rfl⟩ := p.incidence.coords p.moves g gy row
  exact p.not_two ⟨o,p.origin,(negate_coords p g gy neg).1⟩

/-- Even reversible, norm-preserving, single-valued actions commuting
    with every pairing isometry can fail homogeneity. -/
theorem mg_central_counterexample (s : Start Q e f o) :
    ∃ M, (∀ x, ∃ y, M x y) ∧ (∀ y, ∃ x, M x y) ∧
      (∀ {x y z}, M x y → M x z → SameRow Q y z) ∧
      (∀ {x y}, M x y → ∀ a, Projective.pairing Q e x x a ↔ Projective.pairing Q e y y a) ∧
      mg_central Q e M ∧ mg_central_involutive Q M ∧
      ¬ mg_central_line Q e M ∧ ¬ ev_pull Q M := by
  have p := s.1.spine
  have c : mg_central Q e (mg_central_switch Q e o) := mg_central_switch_commutes s
  have all := mg_central_switch_total p
  have no : ¬ mg_central_line Q e (mg_central_switch Q e o) := by
    intro l
    obtain ⟨ee,x,_,_,m,n⟩ := mg_central_switch_moves p
    exact n (pj_same p (mg_central_one Q e x) (mg_central_scale s all c l ee m))
  refine ⟨_,all,?_,fun a b => mg_central_switch_single p a b,
    fun h => mg_central_switch_norm p h,c,
    fun a b => mg_central_switch_single p b (mg_central_switch_reverse p a),
    no,fun h => no (mg_central_line_of_pull p h)⟩
  intro y
  obtain ⟨x,m⟩ := all y
  exact ⟨x,mg_central_switch_reverse p m⟩

#print axioms mg_central
#print axioms mg_central_line
#print axioms mg_central_involutive
#print axioms mg_central_move
#print axioms mg_central_axis
#print axioms mg_central_scale
#print axioms mg_central_line_of_pull
#print axioms mg_central_pull
#print axioms mg_central_of_scale
#print axioms mg_central_homogeneous
#print axioms mg_central_iff
#print axioms mg_central_graph
#print axioms mg_central_one
#print axioms mg_central_square
#print axioms mg_central_classify
#print axioms mg_central_switch
#print axioms mg_central_switch_total
#print axioms mg_central_switch_norm
#print axioms mg_central_switch_reverse
#print axioms mg_central_switch_single
#print axioms mg_central_switch_commutes
#print axioms mg_central_switch_moves
#print axioms mg_central_counterexample

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
