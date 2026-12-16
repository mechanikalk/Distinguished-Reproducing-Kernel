import ReturnCorDatum
import ReturnIntersectionMotion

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

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

variable {Z : Type} {P : Z → Z → Prop} {i' j' o' : Z}
variable {G : X → Z → Prop} {H : Y → Z → Prop}


variable {W : X → Y → Prop} {z₁ z₂ u₁ v₁ w₁ x₁ y₁ r₁ : X}
variable {z₁' z₂' u₁' v₁' w₁' x₁' y₁' r₁' j'₁ : Y}
/-- Extend an ordered orthonormal pair to a change of axes. -/
theorem pure_change (s : Start Q e f o) (uu : Projective.pairing Q e u u e)
    (vv : Projective.pairing Q e v v e) (uv : Projective.pairing Q e u v o) :
    Transport (Projective.pairing Q e) (ReadAxes Q e f u v) := by
  have p := s.1.spine
  have a := s.from_contact
  obtain ⟨_,b,db,ub,rb⟩ := p.orbits.transitive u
  obtain ⟨_,z,_,_,eb,_⟩ := phase p a (cx_ab s) rb
    (axial_normal p rb (normal_image db ub (ix_normal s uu)))
  have d := compose_bridge z db.flip

  obtain ⟨_,jv⟩ := d.right v
  have n := normal_image d.flip jv (ix_normal s vv)
  have silent := (Reproduction.silent_iff p (normal_live p (ix_normal s uu))).mpr
    (square_zero_flip p uv)
  have perp : Same Q u o v := fun t r => ⟨fun g => (p.origin _ g).elim,fun g => (silent t r g).elim⟩
  have keep : PreservesProbes Q (Projective.pairing Q e) := by
    intro x y i j b z
    obtain ⟨_,_,l,_⟩ := pair_value p x y
    obtain ⟨_,_,r,_⟩ := pair_value p i j
    obtain rfl := (probe_equal p l r).mp b
    exact ⟨fun k => pair_unique p l k ▸ r,fun k => pair_unique p r k ▸ l⟩
  obtain ⟨_,m,ee,fj⟩ := second_action p a keep n
    (d.flip.same ⟨b,eb,ub⟩ (p.bridge_pin d.flip) jv perp)
  have g := compose_bridge (ix_pair_bridge s m) d
  exact ⟨axes_total p u v,axes_onto p g ⟨_,ee,b,eb,ub⟩ ⟨_,fj,jv⟩ a,
    fun k w => axes_pair p a g ⟨_,ee,b,eb,ub⟩ ⟨_,fj,jv⟩ k w⟩

/-- The transverse mark has no contacts on the reference axis. -/
theorem pure_quiet (p : Spine Q e f o) : sx_quiet Q e f :=
  fun _ r h => p.origin _ ((p.high _ r).mpr h)

/-- A forward incidence condition already reflects incidence. -/
theorem pure_reflect (p : Spine Q e f o) (ax : pj_axis Q e o)
    (m : pmv_pair Q M N) : sc_pair Q M N :=
  pmv_reflect (fun _ _ => p.symmetric)
    (fun a r => (ax a r).imp id (fun ⟨⟨u,v,d,b⟩,_⟩ => ⟨u,v,pmv_of d,b⟩))
    (ge_off (fun _ _ => p.symmetric) p.upright (pure_quiet p)) m

theorem pure_row_of_turn (p : Spine Q e f o) (ax : pj_axis Q e o)
    (d : sc_turn Q D) : sgl_row Q e D := by
  intro x u v eu xv H J m
  have r := d.2.2 xv eu H J (pure_reflect p ax m)
  constructor
  · rintro ⟨a,ea,k⟩
    obtain ⟨b,ub,l⟩ := r.mp ⟨a,ea,p.symmetric k⟩
    exact ⟨b,ub,p.symmetric l⟩
  rintro ⟨b,ub,l⟩
  obtain ⟨a,ea,k⟩ := r.mpr ⟨b,ub,p.symmetric l⟩
  exact ⟨a,ea,p.symmetric k⟩

/-- Use the same origin-fixing translations and paired motions as in
    the incidence chart. Commutation of all scalar products forces
    simultaneous actions to preserve every probe, at every pair. -/
theorem pure_simultaneous (s : Start Q e f o) (d : sc_pair Q D D) : sc_turn Q D := by
  have p := s.1.spine
  have sym : ∀ x y, Q x y → Q y x := fun _ _ => p.symmetric
  refine ⟨d.1.1,d.1.2.1,?_⟩
  intro x y u v xu yv M N m
  obtain ⟨b,yb⟩ := m.1.1 y
  obtain ⟨c,vc⟩ := m.1.1 v
  obtain ⟨a,ba⟩ := d.1.1 b
  have row := s.2.1 o p.origin D M (sc_parallel p d) (sc_parallel p m)
    (sc_fixed p d) (sc_fixed p m) y v b a c yv yb ba vc
  have ac : Q u a ↔ Q u c :=
    ⟨fun h => p.symmetric ((row u).mp (p.symmetric h)),
     fun h => p.symmetric ((row u).mpr (p.symmetric h))⟩
  exact (rb_hit sym m yb x).trans ((d.2.2 xu ba).trans (ac.trans (rb_hit sym m vc u).symm))

theorem pure_exchange (p : Spine Q e f o) (ax : pj_axis Q e o) :
    ∃ D, Bridge Q Q D ∧ D f e ∧ sgl_row Q e D := by
  obtain ⟨_,d,_,fe⟩ := probe_exchange p
  exact ⟨_,probe_bridge d,fe,pure_row_of_turn p ax
    (sc_turn_of (fun _ _ => p.symmetric) (sx_graph (fun _ _ => p.symmetric) p.origin p.unit) d)⟩

theorem pure_normalize (h : cor_roots Q e f) (s : Start Q e f o)
    (nx : ¬ Origin Q x) :
    ∃ y t, (idc_core Q e f o x → idc_core Q e f o y) ∧ Projective.pairing Q e y y e ∧
      ProjectiveScale Q e t x y ∧ ¬ Origin Q t := by
  have p := s.1.spine
  have cl := idc_closed Q e f o
  obtain ⟨a,ra,xx,_⟩ := pair_value p x x
  have na : ¬ Origin Q a := fun w => nx (diagonal_null p (p.pin w ▸ xx))
  obtain ⟨r,sr,rr⟩ := cor_sqrt h s (diagonal_square p s.from_contact xx)
  have ar := norm_square_fixed p sr
  have nr := (live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr rr) na).1
  obtain ⟨t,rt,nt,inv,rev,_⟩ := p.two_sided_inverse ar.1 nr
  obtain ⟨y,w⟩ := scale_full p rt x
  have ty (u : idc_core Q e f o x) := cl.2.2.2.2.1 (cl.2.2.2.2.2.1 (ix_pair s u u xx) rr) inv
  have yx := scale_pairing_left p w xx (p.inverse_undo rev rr)
  obtain ⟨_,_,xy,_⟩ := pair_value p x y
  have eq := adjoint_unique p (pair_hermitian p yx xy) ar
  exact ⟨y,t,fun u => ix_scale s (ty u) u w,scale_pairing_left p w (eq ▸ xy) rev,w,nt⟩

/-- The conjugate quarter-turn is a second generated unit vector. -/
theorem pure_mate (s : Start Q e f o)
    (xx : Projective.pairing Q e x x e) :
    ∃ y, (idc_core Q e f o x → idc_core Q e f o y) ∧ Projective.pairing Q e y y e ∧ Projective.pairing Q e x y o := by
  have p := s.1.spine
  have l := Seed.moves p.incidence p.moves
  have cl := idc_closed Q e f o
  obtain ⟨a,b,g⟩ := p.cover x
  obtain ⟨c,ac⟩ := adjoint_exists p g.1
  obtain ⟨d,bd⟩ := adjoint_exists p g.2.1
  obtain ⟨k,dk⟩ := l.solve p.origin bd.1 (zero_axis p.origin)
  have rk := ((p.incidence.projective_plus p.moves _ _ _).mpr dk).2.1
  obtain ⟨j,kj⟩ := adjoint_exists p rk
  obtain ⟨_,zero,bj⟩ := (bd.reverse p).negative p kj ⟨_,p.origin,dk⟩
  have neg : Plus Q e f b j o := p.pin zero ▸ bj
  obtain ⟨y,w⟩ := p.incidence.make p.moves rk ac.1
  obtain ⟨_,aa⟩ := p.product g.1 ac.1
  obtain ⟨_,bb⟩ := p.product g.2.1 bd.1
  obtain ⟨_,sum⟩ := l.sum_exists p.origin (product_axis aa) (product_axis bb)
  have eq := pair_unique p (pair_grid p g g ac bd aa bb sum) xx
  have yy := pair_grid p w w kj (ac.reverse p) (cx_negative_mul p dk neg (cx_ab s bb))
    (cx_ab s aa) (l.commute p.origin sum)
  obtain ⟨_,ab⟩ := p.product g.1 g.2.1
  obtain ⟨_,aj⟩ := p.product g.1 kj.1
  exact ⟨y,fun u => cl.2.2.2.2.2.2 (cl.2.2.1 (ix_adjoint s (ix_coords s u g).2 bd) dk)
    (ix_adjoint s (ix_coords s u g).1 ac) w,
    eq ▸ yy,pair_grid p g w kj (ac.reverse p) aj (cx_ab s ab)
      (l.commute p.origin (p.left_dist neg ab aj (p.times_zero_right g.1)))⟩

/-- Move a point to the line by an exact transport of the recovered
    pairing. When the point is generated, the motion restricts in both
    directions to the generated part. -/
theorem pure_transport (h : cor_roots Q e f) (s : Start Q e f o) (x : X) :
    ∃ D y, Transport (Projective.pairing Q e) D ∧ D x y ∧ Radial Q e y ∧
      (idc_core Q e f o x → ∀ {a b}, D a b → (idc_core Q e f o a ↔ idc_core Q e f o b)) := by
  have p := s.1.spine
  obtain ⟨_,_,g,i,r⟩ := p.orbits.transitive x
  rcases p.split r with z|k
  · have eq := p.pin ((g.origin i).mpr z)
    have tr : Transport (Projective.pairing Q e) Eq :=
      ⟨fun x => ⟨x,rfl⟩,fun y => ⟨y,rfl⟩,fun l r _ => l ▸ r ▸ Iff.rfl⟩
    exact ⟨_,_,tr,rfl,eq.symm ▸ zero_axis p.origin,fun _ {_ _} t => t ▸ Iff.rfl⟩
  obtain ⟨a,t,ua,aa,w,nt⟩ := pure_normalize h s (fun z => k ((g.origin i).mp z))
  obtain ⟨b,ub,bb,ab⟩ := pure_mate s aa
  have change := pure_change s aa bb ab
  obtain ⟨_,ra,xa,_⟩ := pair_value p x a
  obtain ⟨_,rb,xb,_⟩ := pair_value p x b
  obtain ⟨_,m⟩ := p.product w.1 rb
  have eq := pair_unique p (scale_pairing_left p w xb m) ab
  have zero := PencilMoves.cancel_factor p.incidence.rays nt (eq ▸ m) (p.times_zero_right w.1)
  exact ⟨_,_,change,⟨_,_,xa,zero ▸ xb,p.row_zero ra⟩,ra,
    fun u {_ _} l => ix_invariant s (ua u) (ub (ua u)) change l⟩

theorem pure_move (h : rf_law Q e o) (s : Start Q e f o) (u : idc_core Q e f o x) :
    ∃ D y, Bridge Q Q D ∧ D x y ∧ Radial Q e y ∧
      ∀ {a b}, D a b → (idc_core Q e f o a ↔ idc_core Q e f o b) := by
  obtain ⟨_,_,d,w,r,c⟩ := pure_transport (cor_full h s) s x
  exact ⟨_,_,ix_pair_bridge s d,w,r,fun i => c u i⟩

#print axioms pure_change
#print axioms pure_quiet
#print axioms pure_reflect
#print axioms pure_row_of_turn
#print axioms pure_simultaneous
#print axioms pure_exchange
#print axioms pure_normalize
#print axioms pure_mate
#print axioms pure_transport
#print axioms pure_move
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
