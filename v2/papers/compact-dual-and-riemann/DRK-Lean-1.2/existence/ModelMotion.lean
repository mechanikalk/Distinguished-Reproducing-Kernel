import ModelSymmetry

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000

/-! ## NativeNormTrace -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation AreaLaw
open NativeIncidencePlane (Origin Plus)
variable {X : Type} {Q : X → X → Prop}
variable {e f o x y r : X}

theorem norm_sum_live (p : Spine Q e f o) (sx : SquareValue Q e f x)
    (sy : SquareValue Q e f y) (lx : ¬ Origin Q x) (add : Plus Q e f x y r) :
    ¬ Origin Q r := by
  obtain ⟨_,_,hx,mx⟩ := sx
  obtain ⟨_,_,hy,my⟩ := sy
  intro h
  obtain rfl := p.pin (anisotropic p hx hy mx my add h).1
  exact lx (p.incidence.rays.single (p.times_zero_left hx.1) mx ▸ p.origin)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

/-! ## OrderedHeatSigns -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation AreaLaw Temperature
open NativeIncidencePlane (Origin Plus Times)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b x y z u v : X}

/-- Comparing the two products with a+b eliminates the common term
    ab. Either their common factor vanishes or it can be cancelled. -/
theorem ordered_heat_square_sign (p : Spine Q e f o) (comm : Abelian Q e f)
    (aa : Times Q e f a a x) (bb : Times Q e f b b y) :
    x=y ↔ a=b ∨ Plus Q e f a b o := by
  have op := Seed.moves p.incidence p.moves
  have ra := (product_axes aa).1
  have rb := (product_axes bb).1
  obtain ⟨_,ab⟩ := p.product ra rb
  constructor
  · rintro rfl
    obtain ⟨_,s⟩ := op.sum_exists p.origin ra rb
    rcases p.split s.1 with z|nz
    · exact .inr (p.pin z ▸ s)
    obtain ⟨_,u⟩ := p.product ra s.1
    obtain ⟨_,v⟩ := p.product rb s.1
    have eq := op.single p.origin (p.left_dist s aa ab u)
      (op.commute p.origin (p.left_dist s (comm ab) bb v))
    exact .inl (p.cancel_right nz (eq ▸ u) v)
  rintro (rfl|s)
  · exact p.incidence.rays.single aa bb
  exact op.cancel p.origin (op.commute p.origin (p.left_dist s aa ab (p.times_zero_right ra)))
    (p.left_dist s (comm ab) bb (p.times_zero_right rb))

/-- The two signs cannot both be norms away from the origin.
    This uses anisotropy alone and does not require a temperature. -/
theorem ordered_heat_disjoint (p : Spine Q e f o) (na : ¬ Origin Q a)
    (sa : SquareValue Q e f a) :
    ¬ ∃ b, Plus Q e f a b o ∧ SquareValue Q e f b := by
  rintro ⟨_,s,sb⟩
  exact norm_sum_live p sa sb na s p.origin

/-- If both square roots are represented by norms, they coincide
    even when their common square is zero. -/
theorem ordered_heat_root_unique (p : Spine Q e f o) (comm : Abelian Q e f)
    (sa : SquareValue Q e f a) (sb : SquareValue Q e f b)
    (aa : Times Q e f a a x) (bb : Times Q e f b b x) : a=b := by
  rcases (ordered_heat_square_sign p comm aa bb).mp rfl with eq|s
  · exact eq
  rcases p.split (product_axes aa).1 with z|nz
  · have op := Seed.moves p.incidence p.moves
    exact (p.pin z).trans (op.single p.origin s
      (op.commute p.origin (op.plus_zero (product_axes bb).1 z)))
  exact (ordered_heat_disjoint p nz sa ⟨_,s,sb⟩).elim

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered

/-! ## ScriptSignConverse -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptSign
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation AreaLaw
open NativeIncidencePlane (Plus Times)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d x u t : X}
open OrbitTest
open RayCycle Temperature Ordered

/-- Squaring a scalar also squares its norm. All products and
    adjoints here are graphs on the original point type. -/
theorem script_sign_norm_product (p : Spine Q e f o) (comm : Abelian Q e f)
    (xx : Times Q e f x x a) (adj : Adjoint Q e f a b) (prod : Times Q e f a b d) :
    ∃ c t, Adjoint Q e f x c ∧ Times Q e f x c t ∧ Times Q e f t t d := by
  obtain ⟨c,xc⟩ := adjoint_exists p (product_axes xx).1
  obtain ⟨u,cc⟩ := p.product xc.1 xc.1
  obtain rfl := adjoint_unique p adj (xc.product p xc xx cc)
  obtain ⟨t,xt⟩ := p.product xc.radial xc.1
  exact ⟨c,t,xc,xt,product_rectangle p comm xt xt xx cc prod⟩

theorem script_sign_fixed_root (p : Spine Q e f o) (comm : Abelian Q e f)
    (xx : Times Q e f x x a) (fa : Adjoint Q e f a a) :
    SquareValue Q e f a ∨ ∃ b, Plus Q e f a b o ∧ SquareValue Q e f b := by
  obtain ⟨u,aa⟩ := p.product fa.1 fa.1
  obtain ⟨c,t,xc,xt,tt⟩ := script_sign_norm_product p comm xx fa aa
  have st : SquareValue Q e f t := ⟨_,_,xc,xt⟩
  rcases (ordered_heat_square_sign p comm aa tt).mp rfl with eq|opp
  · exact .inl (eq.symm ▸ st)
  exact .inr ⟨t,opp,st⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptSign

/-! ## ReturnSymFixed -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation AreaLaw
open NativeIncidencePlane (Times)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a c x t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign

/-- Over a represented magnitude, every square root is fixed.
    Its norm has the same square as that magnitude, so the two
    represented values agree. Cancel the live common factor. -/
theorem sy_fixed (p : Spine Q e f o) (ab : Abelian Q e f)
    (sa : SquareValue Q e f a) (xx : Times Q e f x x a) :
    Adjoint Q e f x x := by
  rcases p.split (product_axes xx).1 with zero|live
  · obtain rfl := p.pin zero
    exact adjoint_zero p
  have fa := norm_square_fixed p sa
  obtain ⟨_,aa⟩ := p.product fa.1 fa.1
  obtain ⟨c,t,xc,xt,tt⟩ := script_sign_norm_product p ab xx fa aa
  have eq := ordered_heat_root_unique p ab ⟨_,_,xc,xt⟩ sa tt aa
  exact p.cancel_right live (ab (eq ▸ xt)) xx ▸ xc

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation

/-! ## NativeRechartContact -/
section
open NativeIncidencePlane (Plus)
open AreaLaw
variable {X : Type} {Q : X → X → Prop}
variable {e f g j k x y w o a b c r s t v l : X}
variable (p : Spine Q e f o)
include p

theorem add_second (s : IntrinsicSum Q y v w) (l : Projective.pairing Q e x y a)
    (r : Projective.pairing Q e x v b) (t : Plus Q e f a b c) :
    Projective.pairing Q e x w c := by
  obtain ⟨_,ry,h,_⟩ := pair_value p y x
  obtain ⟨_,rv,k,_⟩ := pair_value p v x
  obtain ⟨_,sum⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin ry rv
  obtain ⟨_,_,j,_⟩ := pair_value p x w
  have g := pair_hermitian p (add_first p s h k sum) j
  exact adjoint_unique p g (Adjoint.add p (pair_hermitian p h l) (pair_hermitian p k r) sum t) ▸ j

end

/-! ## NativeFactorsAdjoint -/
section
open AreaLaw
open PencilMoves (product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f g j k x y w o a b c r s t u v l : X}
variable (p : Spine Q e f o)
include p

theorem deflection_pair (d : Deflect Q e x y w u) (t : Deflect Q e y x k j)
    (g : Projective.pairing Q e u k a) : Projective.pairing Q e w j a := by
  obtain ⟨_,_,wy,v,s⟩ := (deflect_iff p).mp d
  obtain ⟨_,c,kx,b,h⟩ := (deflect_iff p).mp t
  obtain ⟨_,_,xk,_⟩ := pair_value p x k
  obtain ⟨_,_,yw,_⟩ := pair_value p y w
  obtain ⟨_,_,wk,_⟩ := pair_value p w k
  obtain ⟨_,l⟩ := p.product wy.1 xk.1
  obtain ⟨_,r⟩ := p.product kx.1 yw.1
  have bk := scale_pairing_left p b yw r
  obtain ⟨_,_,wb,_⟩ := pair_value p w c
  have ad := (pair_hermitian p kx xk).product p (pair_hermitian p yw wy) r l
  have eq := adjoint_unique p (pair_hermitian p bk wb) ad
  obtain ⟨_,plus⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin wk.1 (product_axis l)
  obtain rfl := pair_unique p g (add_first p s wk (scale_pairing_left p v xk l) plus)
  exact add_second p h wk (eq ▸ wb) plus

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation AreaLaw
open NativeIncidencePlane (Origin)

/-! ## ReturnReflexCanonical -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b d h i j k m x y z w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open NativeIncidencePlane (Same)
open ScriptSign
variable {s : X}

theorem rf_total (p : Spine Q e f o) (x y w : X) : ∃ u, Deflect Q e x y w u := by
  obtain ⟨_,ra,h,_⟩ := pair_value p w y
  obtain ⟨v,s⟩ := scale_full p ra x
  obtain ⟨_,a⟩ := sum_full p w v
  exact ⟨_,(deflect_iff p).mpr ⟨_,_,h,s,a⟩⟩

theorem rf_neutral (p : Spine Q e f o) (r : Origin Q x) (h : Deflect Q e x y w u) :
    SameRow Q w u := by
  obtain rfl := p.pin r
  obtain ⟨_,v,_,sc,s⟩ := (deflect_iff p).mp h
  have z := padded_scale p sc
  subst v
  exact (sum_laws p).single ((sum_laws p).reversible.zero p.origin w).2 s

theorem rf_parallel (p : Spine Q e f o) (nk : ¬ Origin Q k) (same : Same Q k x t)
    (h : Deflect Q e x y w u) (j : Deflect Q e t y w v) : Same Q k u v := by
  obtain ⟨_,_,a,sx,ax⟩ := (deflect_iff p).mp h
  obtain ⟨_,_,b,st,at'⟩ := (deflect_iff p).mp j
  obtain rfl := pair_unique p a b
  obtain ⟨_,d,de⟩ := p.moves.dilations _ sx.1
  obtain ⟨_,dx,rx⟩ := (ev_scale_iff p d de).mpr sx
  obtain ⟨_,dt,rt⟩ := (ev_scale_iff p d de).mpr st
  refine (sum_laws p).reversible.compatible nk (fun _ _ => Iff.rfl) ?_ ax at'
  exact fun i ri => (rx i).symm.trans ((d.compatible nk same dx dt i ri).trans (rt i))

theorem rf_collapse (p : Spine Q e f o) (anc : Anchor Q e) (hit : Q w y)
    (h : Deflect Q e w y w u) : Origin Q u := by
  obtain ⟨_,_,a,sc,s⟩ := (deflect_iff p).mp h
  obtain ⟨_,z,neg⟩ := (anchor_edge p.incidence p.moves anc a.1).mp ((pair_hit p a).mp hit)
  have m := add_scaled p sc s ((p.incidence.projective_plus p.moves _ _ _).mpr neg)
  exact (pj_zero p z m).symm ▸ p.origin

theorem rf_adjoint (p : Spine Q e f o) (h : Deflect Q e x y w u)
    (j : Deflect Q e y x k v) : Q u k ↔ Q w v := by
  obtain ⟨_,_,pair,_⟩ := pair_value p u k
  exact (pair_hit p pair).trans (pair_hit p (deflection_pair p h j pair)).symm

end

/-! ## ReturnReflexRule -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {A : X → X → X → X → Prop} {r : X}

/-- No addition, scalar operation, marked frame or displacement rule.
    For each fixed probe and state, changing the first point respects
    all equal projections. A contact returns its own point to the
    empty row. Interchanging both pairs preserves incidence. -/
def rf_rule (Q : X → X → Prop) (A : X → X → X → X → Prop) :=
  (∀ y w, rf_axis Q (fun x u => A x y w u) w) ∧
  (∀ x y, Q x y → ∃ u, A x y x u ∧ Origin Q u) ∧
  ∀ {x y w k u v}, A x y w u → A y x k v → Q w v → Q u k

theorem rf_example (p : Spine Q e f o) (anc : Anchor Q e) :
    rf_rule Q (Deflect Q e) :=
  ⟨fun y w => ⟨fun x => rf_total p x y w,fun z h => rf_neutral p z h,
    fun nk m h j => rf_parallel p nk m h j⟩,
    fun x y c => by
      obtain ⟨u,h⟩ := rf_total p x y x
      exact ⟨u,h,rf_collapse p anc c h⟩,
    fun h t => (rf_adjoint p h t).mpr⟩

theorem rf_take (r : rf_rule Q A) (x y w : X) : ∃ u, A x y w u := (r.1 y w).1 x

theorem rf_raw (sym : ∀ x y, Q x y → Q y x) (r : rf_rule Q A)
    (h : A x y w u) (t : A y x k v) : Q u k ↔ Q w v :=
  ⟨fun l => sym _ _ (r.2.2 t h (sym _ _ l)),r.2.2 h t⟩

theorem rf_at_contact (p : Spine Q e f o) (anc : Anchor Q e) (r : rf_rule Q A)
    (hit : Q w y) (h : A x y w u) : Deflect Q e x y w u := by
  obtain ⟨a,_,axis⟩ := rf_affine p (r.1 y w)
  obtain ⟨i,ii,zi⟩ := r.2.1 w y hit
  obtain ⟨_,si,ai⟩ := axis ii
  obtain ⟨j,jj⟩ := rf_total p w y w
  have zj := rf_collapse p anc hit jj
  obtain ⟨_,_,wy,sj,aj⟩ := (deflect_iff p).mp jj
  have same : SameRow Q i j := fun t =>
    ⟨fun c => (zi t c).elim,fun c => (zj t c).elim⟩
  have eq := (sum_laws p).cancel ai aj same
  obtain ⟨ra,D,b,d,de,db,bi⟩ := si
  have sc : ProjectiveScale Q e a w _ :=
    ⟨ra,D,b,d,de,db,fun t => (bi t).trans (eq t)⟩
  have val := fixed_scale p (fun z => z _ hit) sc sj
  obtain ⟨v,sv,av⟩ := axis h
  exact (deflect_iff p).mpr ⟨a,v,val.symm ▸ wy,sv,av⟩

end

/-! ## ReturnReflexForce -/
section
open PencilMoves (zero_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h i j k m x y w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {s : X}
variable {A : X → X → X → X → Prop} {r : X}

/-- The swapped incidence at one contact determines the full
    dependence on x, including the otherwise untested inputs. -/
theorem rf_force (p : Spine Q e f o) (anc : Anchor Q e) (r : rf_rule Q A)
    (h : A x y w u) : Deflect Q e x y w u := by
  rcases ev_origin p w with ow|nw
  · have ou : Origin Q u := by
      intro k uk
      obtain ⟨_,t⟩ := rf_take r y x k
      exact ow _ ((rf_raw (fun _ _ => p.symmetric) r h t).mp uk)
    have eqw := p.pin ow
    have equ := p.pin ou
    subst w u
    obtain ⟨v,sv⟩ := scale_full p (zero_axis p.origin) x
    have eqv := pj_zero p p.origin sv
    subst v
    exact (deflect_iff p).mpr
      ⟨o,o,origin_pair p y,sv,((sum_laws p).reversible.zero p.origin o).1⟩
  obtain ⟨a,_,axis⟩ := rf_affine p (r.1 y w)
  obtain ⟨b,rb,wy,_⟩ := pair_value p w y
  obtain ⟨i,k,c,check⟩ := rf_detector p anc nw rb
  obtain ⟨_,j⟩ := rf_take r y i k
  have back := rf_at_contact p anc r (p.symmetric c) j
  obtain ⟨_,d⟩ := rf_total p i y w
  obtain ⟨_,_,wy',sc,s⟩ := (deflect_iff p).mp d
  have hit := (check sc s).mpr (pair_unique p wy' wy)
  obtain ⟨_,m⟩ := rf_take r i y w
  obtain ⟨_,si,ai⟩ := axis m
  have eq := (check si ai).mp (r.2.2 m j ((rf_adjoint p d back).mp hit))
  obtain ⟨v,sv,av⟩ := axis h
  exact (deflect_iff p).mpr ⟨a,v,eq.symm ▸ wy,sv,av⟩

/-- The rule entails the full adjoint identity for all scaled tests. -/
theorem rf_all_probes (p : Spine Q e f o) (anc : Anchor Q e) (r : rf_rule Q A)
    (h : A x y w u) (t : A y x k v) : SameProbes Q u k w v := by
  obtain ⟨_,_,uk,_⟩ := pair_value p u k
  exact (probe_equal p uk
    (deflection_pair p (rf_force p anc r h) (rf_force p anc r t) uk)).mpr rfl

theorem rf_map (p : Spine Q e f o) (anc : Anchor Q e) (r : rf_rule Q A)
    (x y : X) : ev_pull Q (A x y) := by
  refine ⟨rf_take r x y,?_⟩
  intro k
  obtain ⟨j,t⟩ := rf_take r y x k
  exact ⟨j,fun h D d => (rf_all_probes p anc r h t D d).symm⟩

end

/-! ## ReturnReflexCycle -/
section
open PencilMoves (zero_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b h k x w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {A : X → X → X → X → Prop} {r : X}

theorem rf_shift (p : Spine Q e f o) (anc : Anchor Q e) (r : rf_rule Q A)
    (hw : Q w k) (act : A x k w u) : IntrinsicSum Q u x w := by
  obtain ⟨_,v,wk,sv,add⟩ := (deflect_iff p).mp (rf_force p anc r act)
  obtain ⟨_,zo,neg⟩ := (anchor_edge p.incidence p.moves anc wk.1).mp ((pair_hit p wk).mp hw)
  obtain ⟨a,xa⟩ := sum_full p x v
  have oa := pj_zero p zo (add_scaled p sv xa ((p.incidence.projective_plus p.moves _ _ _).mpr neg))
  subst a
  obtain ⟨b,ub⟩ := sum_full p u x
  have laws := sum_laws p
  have eq := laws.assoc add (negate_reverse p xa) ub (laws.reversible.zero p.origin w).2
  exact (laws.read laws.reversible.toProbeSum).mpr ⟨b,ub,eq⟩

theorem rf_cycle_test (p : Spine Q e f o) (ux : IntrinsicSum Q u x w)
    (vt : IntrinsicSum Q v t u) : SameRow Q v w ↔ IntrinsicSum Q x t o := by
  have laws := sum_laws p
  constructor
  · intro same
    obtain ⟨a,ta⟩ := sum_full p t x
    obtain ⟨b,vb⟩ := sum_full p v a
    have eq := laws.assoc vt ta ux vb
    have zero := laws.cancel (laws.reversible.zero p.origin v).2 vb
      (fun k => (same k).trans (eq k))
    have oa := p.pin (show Origin Q a from fun k h => p.origin k ((zero k).mpr h))
    subst a
    exact negate_reverse p ta
  intro h
  have eq := laws.assoc vt (negate_reverse p h) ux (laws.reversible.zero p.origin v).2
  exact fun k => (eq k).symm

theorem rf_cycle_iff (p : Spine Q e f o) (anc : Anchor Q e) (r : rf_rule Q A) :
    rf_cycle Q A x t ↔ IntrinsicSum Q x t o := by
  constructor
  · rintro ⟨_,_,_,_,wk,uk,aw,au,back⟩
    exact (rf_cycle_test p (rf_shift p anc r wk aw) (rf_shift p anc r uk au)).mp back
  intro sum
  have perp : ∃ k, ¬ Origin Q k ∧ Projective.pairing Q e x k o := by
    rcases ev_origin p x with ox|nx
    · exact ⟨e,p.unit,p.pin ox ▸ origin_pair p e⟩
    exact rf_live p nx (zero_axis p.origin)
  obtain ⟨k,nk,xk⟩ := perp
  obtain ⟨_,_,_,rn,_,hn⟩ := id anc
  obtain ⟨w,kw⟩ := row_probe_value p nk rn
  have wk := p.symmetric ((pair_hit p kw).mpr (p.symmetric hn))
  obtain ⟨u,aw⟩ := rf_take r x k w
  have ux := rf_shift p anc r wk aw
  obtain ⟨_,ra,uk,_⟩ := pair_value p u k
  have same := add_first p ux uk xk ((Seed.moves p.incidence p.moves).plus_zero ra p.origin)
  have hit := (pair_hit p uk).mpr ((pair_hit p same).mp wk)
  obtain ⟨v,au⟩ := rf_take r t k u
  exact ⟨k,w,u,v,wk,hit,aw,au,(rf_cycle_test p ux (rf_shift p anc r hit au)).mpr sum⟩

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

/-! ## NativeTriangleMotion -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation
open AreaLaw
variable {X : Type} {Q : X → X → Prop}
variable {e f g x y o a b r u v l m : X}
variable {D : X → X → Prop}

def ProbeSymmetry (Q D : X → X → Prop) :=
  (∀ x, ∃ y, D x y) ∧ (∀ y, ∃ x, D x y) ∧
    ∀ {x y u v}, D x u → D y v → SameProbes Q x y u v

theorem probe_symmetry_iff (p : Spine Q e f o) :
    ProbeSymmetry Q D ↔ Transport (Projective.pairing Q e) D := by
  refine ⟨fun m => ⟨m.1,m.2.1,fun a b => probe_pair p (m.2.2 a b)⟩,fun m =>
    ⟨m.1,m.2.1,?_⟩⟩
  intro x y u v l r
  obtain ⟨_,_,g,_⟩ := pair_value p x y
  exact (probe_equal p g ((m.2.2 l r _).mp g)).mpr rfl

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation AreaLaw

/-! ## BinaryReturnMoveProbe -/
section
variable {X : Type} {Q : X → X → Prop}
variable {a b m : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {R : X → X → Prop}

/-- These transports compare propositions pointwise.
    No identity between the relation-valued functions is required. -/
theorem bn_move_symmetry (s : Equivalent Q R) (m : ProbeSymmetry Q D) :
    ProbeSymmetry R D :=
  ⟨m.1,m.2.1,fun a b => probes_under s (m.2.2 a b)⟩

end

/-! ## SymmetryCoreAxis -/
section
variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b h l m x y : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M N : X → X → Prop}

theorem sc_probe (s : Equivalent Q (Links K)) :
    ProbeHit Q M x y ↔ ProbeHit (Links K) M x y :=
  exists_congr fun _ => and_congr Iff.rfl (s _ _)

theorem sc_coupled (s : Equivalent Q (Links K)) (m : sc_turn Q D) : Coupled K D :=
  ⟨m.1,m.2.1,fun l r _ _ p => (sc_probe s).symm.trans
    ((m.2.2 l r _ _ (sc_pair_of s p)).trans (sc_probe s))⟩

theorem sc_turn_of (sym : ∀ x y, Q x y → Q y x) (s : Equivalent Q (Links (sx_edges Q e o)))
    (m : ProbeSymmetry Q D) : sc_turn Q D := by
  have h := bn_move_symmetry s m
  exact ⟨m.1,m.2.1,fun a b _ _ p => (sc_probe s).trans
    ((rl_probes (h.2.2 a b) (sc_link sym s p)).trans (sc_probe s).symm)⟩

theorem sc_parallel (p : Spine Q e f o) (m : sc_pair Q M N) :
    Generation.Parallel Q M := by
  have sym : ∀ x y, Q x y → Q y x := fun _ _ => p.symmetric
  have s := sx_graph sym p.origin p.unit
  exact parallel_under s.reverse (sc_link sym s m).parallel

theorem sc_fixed (p : Spine Q e f o) (m : sc_pair Q M N) : M o o := by
  obtain ⟨x,ox⟩ := m.1.1 o
  exact p.pin ((sc_origin m ox).mp p.origin) ▸ ox

end

/-! ## SymmetryCoreProducts -/
section
open NativeIncidencePlane (Radial Times)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a m x u : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {M N : X → X → Prop}

theorem sc_product (p : Spine Q e f o) (m : sc_pair Q M N) (ea : M e a)
    (rx : Radial Q e x) (xu : M x u) : Times Q e f a x u :=
  p.parallel_product (sc_parallel p m) (sc_fixed p m) ea rx xu

end

/-! ## ReturnResidualAdjoint -/
section
open NativeIncidencePlane (Origin Times)
open PencilMoves (product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b m x y z u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {M N : X → X → Prop}

/-- At the unit contact the two product orders coincide. The
    antipode is central, and its live right factor can be cancelled. -/
theorem rs_swap_contact (p : Spine Q e f o) (anc : Anchor Q e)
    (xy : Times Q e f x y u) (yx : Times Q e f y x v) (hit : Q e u) : Q e v := by
  obtain ⟨_,z,neg⟩ := (anchor_edge p.incidence p.moves anc (product_axis xy)).mp hit
  obtain rfl := p.pin z
  have nu : ¬ Origin Q u := fun bad => bad _ (p.symmetric hit)
  have ny := (live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr xy) nu).2
  obtain ⟨_,uy⟩ := p.product (product_axis xy) (product_axes xy).2
  have vy := p.associate yx xy (rs_minus p neg uy)
  exact (p.cancel_right ny uy vy) ▸ hit

/-- The two legs of a paired motion already encode an adjoint pair.
    This uses order reversal only at the unit contact. -/
theorem rs_adjoint (p : Spine Q e f o) (anc : Anchor Q e) (m : sc_pair Q M N)
    (ea : M e a) (be : N b e) : Adjoint Q e f a b := by
  have ra := (p.aligned_axis a).mp (m.1.aligned ea)
  have rb := (p.aligned_axis b).mp ((m.2.1.2.2 be e).mpr ⟨e,.inl rfl,fun _ => Iff.rfl⟩)
  apply (adjoint_iff p ra rb).mpr
  intro t v ta
  obtain ⟨u,tu⟩ := m.1.1 t
  have at' := sc_product p m ea (product_axes ta).1 tu
  constructor
  · intro bt
    exact rs_swap_contact p anc at' ta (p.symmetric ((m.2.2 tu be).mp (p.symmetric bt)))
  intro ev
  exact p.symmetric ((m.2.2 tu be).mpr (p.symmetric (rs_swap_contact p anc ta at' ev)))

end

/-! ## ReturnResidualUnit -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b h j k m x y w u v : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {M N : X → X → Prop}

/-- A unit factor and the inverse of its adjoint coincide. Thus the
    paired motions agree at e and faithfulness identifies all their rows. -/
theorem rs_common (p : Spine Q e f o) (anc : Anchor Q e) (loc : ct_axis Q e o)
    (ua : UnitFactor Q e f a) : ∃ M, sc_pair Q M M ∧ M e a := by
  obtain ⟨k,adj,ak⟩ := ua
  have ⟨na,nk⟩ := live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr ak) p.unit
  obtain ⟨M,N,m,ea⟩ := (ct_partner loc adj.radial).resolve_left
    (fun eq => na (eq.symm ▸ p.origin))
  obtain ⟨b,be⟩ := m.2.1.2.1 e
  have bk := adjoint_unique p (rs_adjoint p anc m ea be) adj
  subst b
  have sym : ∀ x y, Q x y → Q y x := fun _ _ => p.symmetric
  have swap := sc_swap sym m
  obtain ⟨j,ej⟩ := m.2.1.1 e
  have ja := p.cancel_right nk (sc_product p swap ej adj.1 be) ak
  subst j
  have neq : e≠o := fun eq => p.unit (eq.symm ▸ p.origin)
  refine ⟨M,⟨m.1,m.1,?_⟩,ea⟩
  intro x y u v xu yv
  obtain ⟨w,yw⟩ := m.2.1.1 y
  have row := ct_faithful sym p.unit neq loc m swap ea ej (fun _ => Iff.rfl) yv yw
  exact (m.2.2 xu yw).trans ⟨fun h => p.symmetric ((row u).mpr (p.symmetric h)),
    fun h => p.symmetric ((row u).mp (p.symmetric h))⟩

end

/-! ## ReturnUnitSign -/
section
open NativeIncidencePlane (Radial Plus Times)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d m x y z u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {H J : X → X → Prop}

/-- Multiplying a+1 on the left by a returns the same sum. When that
sum is live, cancellation identifies a with the reference. -/
theorem uc_sign (p : Spine Q e f o) (aa : Times Q e f a a e) :
    a=e ∨ Plus Q e f a e o := by
  have ops := Seed.moves p.incidence p.moves
  have ra := (product_axes aa).1
  obtain ⟨s,sum⟩ := ops.sum_exists p.origin ra (b:=e) (.inl rfl)
  rcases p.split sum.1 with zero|live
  · exact .inr (p.pin zero ▸ sum)
  obtain ⟨_,prod⟩ := p.product ra sum.1
  obtain rfl := ops.single p.origin (p.left_dist sum aa (p.unit_right ra) prod)
    (ops.commute p.origin sum)
  exact .inl (p.cancel_right live prod (p.unit_left sum.1))

/-- Both signs of the reference are central before scalar commutativity. -/
theorem uc_sign_commute (p : Spine Q e f o) (aa : Times Q e f a a e)
    (rx : Radial Q e x) : CommutesAt Q e f a x := by
  rcases uc_sign p aa with rfl|opposite
  · exact ⟨_,p.unit_left rx,p.unit_right rx⟩
  have sum := (Seed.moves p.incidence p.moves).commute p.origin opposite
  obtain ⟨_,xa,ax⟩ := commute_remainder p sum ⟨_,p.unit_right rx,p.unit_left rx⟩
    ⟨_,p.times_zero_right rx,p.times_zero_left rx⟩
  exact ⟨_,ax,xa⟩

/-- An involutive simultaneous motion acts by a sign at the reference.
Agreement of the two orders there propagates to every row. -/
theorem uc_sign_motion (p : Spine Q e f o) (ax : ct_axis Q e o)
    (sep : ∀ x y, SameRow Q x y → x=y) (d : sc_pair Q D D)
    (sq : ∀ x y z, D x y → D y z → SameRow Q x z) (m : sc_pair Q H J) :
    rs_natural Q D H := by
  obtain ⟨a,ea⟩ := d.1.1 e
  obtain ⟨c,ac⟩ := d.1.1 a
  obtain rfl := sep _ _ (sq e a c ea ac)
  have ra := (p.aligned_axis a).mp (d.1.aligned ea)
  have aa := sc_product p d ea ra ac
  obtain ⟨b,eb⟩ := m.1.1 e
  have rb := (p.aligned_axis b).mp (m.1.aligned eb)
  obtain ⟨_,ab,ba⟩ := uc_sign_commute p aa rb
  obtain ⟨s,bs⟩ := d.1.1 b
  obtain ⟨r,ar⟩ := m.1.1 a
  obtain rfl := p.incidence.rays.single (sc_product p d ea rb bs) ab
  obtain rfl := p.incidence.rays.single (sc_product p m eb ra ar) ba
  have sym : ∀ x y, Q x y → Q y x := fun _ _ => p.symmetric
  have neq : e≠o := fun eq => p.unit (eq.symm ▸ p.origin)
  intro x y u v t xu xy yt uv
  exact ct_faithful sym p.unit neq ax (sc_join m d) (sc_join d m)
    ⟨b,eb,bs⟩ ⟨a,ea,ar⟩ (fun _ => Iff.rfl) ⟨y,xy,yt⟩ ⟨u,xu,uv⟩

end

/-! ## ReturnUnitSkew -/
section
open NativeIncidencePlane (Radial Plus)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b d h i j m x y z w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}

/-- Compare only simultaneous motions. Each unitary factor acts by such a
motion, and applying the Cayley argument to each slot gives skew commutation. -/
theorem uc_skews (p : Spine Q e f o) (anc : Anchor Q e) (ax : ct_axis Q e o)
    (sep : ∀ x y, SameRow Q x y → x=y)
    (test : ∀ D M, sc_pair Q D D → sc_pair Q M M → rs_natural Q D M)
    {x a y b : X} (i : Adjoint Q e f x a) (z : Plus Q e f x a o)
    (j : Adjoint Q e f y b) (w : Plus Q e f y b o) : CommutesAt Q e f x y := by
  have units {u v : X} (hu : UnitFactor Q e f u) (hv : UnitFactor Q e f v) :
      CommutesAt Q e f u v := by
    obtain ⟨D,d,ev⟩ := rs_common p anc ax hv
    obtain ⟨M,m,eu⟩ := rs_common p anc ax hu
    obtain ⟨r,vu⟩ := d.1.1 u
    obtain ⟨s,uv⟩ := m.1.1 v
    obtain rfl := sep _ _ (test D M d m ev eu vu uv)
    exact ⟨_,sc_product p m eu hv.radial uv,sc_product p d ev hu.radial vu⟩
  refine skew_commute p i.radial ?_ j w
  intro u v adj unit
  have hu : UnitFactor Q e f u := ⟨v,adj,unit⟩
  obtain ⟨_,ux,xu⟩ := skew_commute p adj.radial (fun {a b} h t => units hu ⟨b,h,t⟩) i z
  exact ⟨_,xu,ux⟩

/-- The trace is central by mixed commutation. Split and halve twice,
first against a skew factor and then against an arbitrary factor. -/
theorem uc_abelian (p : Spine Q e f o) (mixed : MixedCommute Q e f o)
    (skews : ∀ {x a y b}, Adjoint Q e f x a → Plus Q e f x a o →
      Adjoint Q e f y b → Plus Q e f y b o → CommutesAt Q e f x y) :
    Abelian Q e f := by
  have ops := Seed.moves p.incidence p.moves
  have extend {t x : X} (rt : Radial Q e t)
      (h : ∀ {y b}, Adjoint Q e f y b → Plus Q e f y b o → CommutesAt Q e f t y)
      (rx : Radial Q e x) : CommutesAt Q e f t x := by
    obtain ⟨_,a⟩ := adjoint_exists p rx
    obtain ⟨_,tr⟩ := ops.sum_exists p.origin rx a.1
    obtain ⟨_,double⟩ := ops.sum_exists p.origin rx rx
    obtain ⟨_,_,bd,z,rest⟩ := skew_split p a tr double
    obtain ⟨_,v⟩ := p.product tr.1 rt
    have u := mixed_centre p mixed (a.add p (a.reverse p) tr (ops.commute p.origin tr)) v
    exact skew_halve p rt double (skew_sum p rest ⟨_,u,v⟩ (h bd z))
  intro t x y tx
  obtain ⟨rt,rx⟩ := product_axes tx
  have h {u v : X} (i : Adjoint Q e f u v) (z : Plus Q e f u v o) :
      CommutesAt Q e f t u := by
    obtain ⟨_,ut,tu⟩ := extend i.radial (fun a b => skews i z a b) rt
    exact ⟨_,tu,ut⟩
  obtain ⟨_,tx',xt⟩ := extend rt h rx
  exact p.incidence.rays.single tx' tx ▸ xt

end

/-! ## ReturnUnitMixed -/
section
open NativeIncidencePlane (Radial Plus Times)
open PencilMoves (product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d i j x y u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}

/-- Square roots of the self-adjoint commutators suffice here.
In particular, there is no preferred phase or postulated polar decomposition. -/
theorem uc_mixed (p : Spine Q e f o)
    (roots : ∀ t, Adjoint Q e f t t → ∃ r, Times Q e f r r t)
    (sk : ∀ {x a y b}, Adjoint Q e f x a → Plus Q e f x a o →
      Adjoint Q e f y b → Plus Q e f y b o → CommutesAt Q e f x y) : MixedCommute Q e f o := by
  intro a i j aa ij neg
  rcases p.split ij.radial with silent|live
  · obtain rfl := p.pin silent
    exact ⟨_,p.times_zero_right aa.1,p.times_zero_left aa.1⟩
  obtain ⟨u,ai⟩ := p.product aa.1 ij.radial
  obtain ⟨v,ia⟩ := p.product ij.radial aa.1
  obtain ⟨t,tt,vt,anti⟩ := uc_bracket p sk aa ij neg ai ia
  obtain ⟨r,rr⟩ := roots t tt
  have zero : t=o := (uc_root_cases p sk ij neg live tt anti rr).elim
    (fun self => uc_vanish p sk ij neg live self anti rr) id
  have ops := Seed.moves p.incidence p.moves
  have eq := ops.single p.origin (zero ▸ vt : Plus Q e f v o u)
    (ops.plus_zero (product_axis ia) p.origin)
  exact ⟨_,eq ▸ ai,ia⟩

/-- Once the geometric chart supplies roots, testing pairs of simultaneous
line motions suffices. No mixed pair test is supplied. -/
theorem uc_commute (p : Spine Q e f o) (anc : Anchor Q e) (ax : ct_axis Q e o)
    (sep : ∀ x y, SameRow Q x y → x=y)
    (roots : ∀ x, Radial Q e x → ∃ r, Times Q e f r r x)
    (test : ∀ D M, sc_pair Q D D → sc_pair Q M M → rs_natural Q D M) :
    Abelian Q e f := by
  apply uc_abelian p
  · exact uc_mixed p (fun x xx => roots x xx.1) (fun a b c d => uc_skews p anc ax sep test a b c d)
  exact fun a b c d => uc_skews p anc ax sep test a b c d

end

/-! ## SymmetryCoreReciprocity -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e o a b c d h k m x y z v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M N : X → X → Prop}
local notation "L" => Links K

theorem sc_at (ho : Origin L o) (ax : AxisOrbit K e o)
    (nx : ¬ Origin L x) (a : Aligned L e x) : Partner K e x :=
  (ax.1 x a).resolve_left fun h => nx (h.symm ▸ ho)

theorem sc_orbit (ho : Origin L o) (ax : AxisOrbit K e o) (rot : Orient K e)
    (nx : ¬ Origin L x) (ny : ¬ Origin L y) (a : Aligned L x y) : Partner K x y := by
  obtain ⟨b,⟨D,d,xb⟩,eb⟩ := rot x
  obtain ⟨c,yc⟩ := d.1 y
  have g := Transport.links d
  have pb := sc_at ho ax (fun z => nx ((g.origin xb).mpr z)) eb
  have bc := four_aligned g xb yc a
  have ec : Aligned L e c := by
    obtain ⟨_,_,m,v⟩ := id pb
    exact total_on_axis m v bc
  exact total_orbit_transfer d xb yc pb (sc_at ho ax (fun z => ny ((g.origin yc).mpr z)) ec)

/-- The silence test is symmetric before the chart or the
    normalized displacement has been constructed. -/
theorem sc_reverse (ho : Origin L o) (ax : AxisOrbit K e o) (rot : Orient K e)
    (ny : ¬ Origin L y) (h : sx_quiet L x y) : sx_quiet L y x := by
  intro t rt xt
  have nt : ¬ Origin L t := fun z => z _ (links_swap xt)
  obtain ⟨M,N,m,yt⟩ := sc_orbit ho ax rot ny nt ⟨t,rt,fun _ => Iff.rfl⟩
  obtain ⟨b,bx⟩ := m.2.1.2.1 x
  obtain ⟨a,ra,row⟩ := total_aligned_flip (m.2.1.aligned bx)
  exact h a ra (links_swap ((row y).mpr ((m.swap.link bx yt).mpr xt)))

theorem sc_transfer (s : Equivalent Q (Links K)) : sx_quiet Q x y ↔ sx_quiet (Links K) x y :=
  ⟨fun h t r k => h t ((s.radial _ _).mpr r) ((s _ _).mpr k),
    fun h t r k => h t ((s.radial _ _).mp r) ((s _ _).mp k)⟩

theorem sc_position (s : Equivalent Q (Links K))
    (turn : ∀ x, ∃ y D, sc_turn Q D ∧ D x y ∧ Aligned Q e y) : RawOrient K e := by
  intro x
  obtain ⟨y,D,d,xy,ay⟩ := turn x
  exact ⟨y,D,sc_coupled s d,xy,(aligned_change s _ _).mp ay⟩

theorem sc_orient (s : Equivalent Q (Links (sx_edges Q e o)))
    (rot : RawOrient (sx_edges Q e o) e) : Orient (sx_edges Q e o) e := by
  intro x
  obtain ⟨a,D,d,xa,ea⟩ := rot x
  exact ⟨a,⟨D,sx_keep s d,xa⟩,ea⟩

end

/-! ## ReturnTransBase -/
section
open NativeIncidencePlane (Origin Radial)
variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a h m x y z u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open NativeIncidencePlane (Same)
open ScriptSign
variable {M : X → X → Prop}

/-- One parallel motion. At a single transverse point two successive
    positions have a common contact. The final alternative asks for a
    positive contact on one side of each step. -/
def tr_step (Q : X → X → Prop) (e o : X) (M : X → X → Prop) :=
  Generation.Parallel Q M ∧ M o e ∧
  (∃ f u v, sx_quiet Q e f ∧ M u v ∧ Q u f ∧ Q v f) ∧
  ∀ x y, M x y → Q x e ∨ ∃ t, Radial Q e t ∧ Q y t

/-- Neither a chosen predecessor nor its calibration is supplied. -/
theorem tr_calibrate (zero : Origin Q o) (step : tr_step Q e o M) :
    ∃ a, M a o ∧ Q a e := by
  obtain ⟨a,ao⟩ := step.1.onto o
  exact ⟨a,ao,(step.2.2.2 _ _ ao).resolve_right fun ⟨t,_,ot⟩ => zero t ot⟩

theorem tr_live (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (step : tr_step Q e o M) : ¬ Origin Q e := by
  obtain ⟨a,_,ae⟩ := tr_calibrate zero step
  exact fun z => z a (sym _ _ ae)

/-- The contact alternative used by the earlier geometric base is
    forced by the displacement. -/
theorem tr_resolve (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (step : tr_step Q e o M) (y : X) :
    (∃ t, Radial Q e t ∧ Q y t) ∨ sx_quiet Q e y := by
  have ne := tr_live sym zero step
  obtain ⟨a,ao,ae⟩ := tr_calibrate zero step
  obtain ⟨x,xy⟩ := step.1.onto y
  rcases step.2.2.2 x y xy with xe|hit
  · have s := (step.1.compare ne xy ao).mp (rb_shift_meet sym xe ae)
    exact .inr fun t rt q => zero t ((s t rt).mp q)
  exact .inl hit

theorem tr_self (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (step : tr_step Q e o M) : ¬ sx_quiet Q e e := by
  have ne := tr_live sym zero step
  obtain ⟨a,ao,ae⟩ := tr_calibrate zero step
  intro quiet
  have same : Same Q e o e := fun t rt =>
    ⟨fun h => (zero t h).elim,fun h => (quiet t rt h).elim⟩
  exact zero e (((step.1.compare ne ao step.2.1).mpr same e (.inl rfl)).mp ae)

theorem tr_move (s : Equivalent Q (Links K)) (step : tr_step Q e o M) :
    tr_step (Links K) e o M := by
  obtain ⟨m,oe,⟨f,u,v,q,uv,uf,vf⟩,test⟩ := step
  refine ⟨parallel_under s m,oe,⟨f,u,v,(sc_transfer s).mp q,uv,(s u f).mp uf,
    (s v f).mp vf⟩,?_⟩
  intro x y xy
  exact (test _ _ xy).imp (s _ _).mp fun ⟨t,r,h⟩ => ⟨t,(s.radial _ _).mp r,(s _ _).mp h⟩

end

/-! ## ReturnTransLayers -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b d h l x y z u v : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}

/-- The relational iteration can be transferred without asserting
    equality between functions or equality between propositions. -/
theorem tr_layers (s : Equivalent Q (Links K)) (r : sx_return Q e) :
    sx_return (Links K) e := by
  obtain ⟨S,l,se,all⟩ := r
  let P := fun U : X → Prop => ∃ V, sx_layer (Links K) e V ∧ ∀ x, U x ↔ V x
  have base : P (sx_quiet Q e) :=
    ⟨_,fun _ first _ => first,fun _ => sc_transfer s⟩
  have step : ∀ U, P U → P (sx_next Q U) := by
    rintro U ⟨V,h,b⟩
    refine ⟨sx_next (Links K) V,fun R first more => more V (h R first more),?_⟩
    intro z
    constructor
    · rintro ⟨y,n,u,q⟩
      exact ⟨y,fun a => n ((s.origin y).mpr a),(b y).mp u,(sc_transfer s).mp q⟩
    rintro ⟨y,n,u,q⟩
    exact ⟨y,fun a => n ((s.origin y).mp a),(b y).mpr u,(sc_transfer s).mpr q⟩
  obtain ⟨V,v,b⟩ := l P base step
  exact ⟨V,v,(b e).mp se,fun x h => (aligned_change s e x).mp (all x ((b x).mpr h))⟩

/-- A genuine contact at the reference gives contacts at every live
    point, without a global decidability or choice principle. -/
theorem tr_filled (ho : Origin (Links K) o) (ax : AxisOrbit K e o)
    (rot : Orient K e) (ea : Links K e a) (nf : ¬ Origin (Links K) f) :
    ∃ u, Links K u f := by
  obtain ⟨b,⟨D,d,fb⟩,ab⟩ := rot f
  have br := Transport.links d
  obtain ⟨_,_,p,eb⟩ := sc_at ho ax (fun z => nf ((br.origin fb).mpr z)) ab
  obtain ⟨y,ay⟩ := p.2.1.1 a
  obtain ⟨x,xy⟩ := br.right y
  exact ⟨x,links_swap ((br.edge fb xy).mpr ((p.link eb ay).mp ea))⟩

end

/-! ## ReturnTransLines -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {K : X → X → X → Prop}
variable {e f o a c d h j k m x y z t : X}
open OrbitTest
open RayCycle Temperature Ordered
open NativeIncidencePlane (Same)
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
local notation "L" => Links K

/-- A turn carries a transverse direction back to each point. -/
theorem tr_perp (ho : Origin L o) (ne : ¬ Origin L e) (ax : AxisOrbit K e o)
    (rot : Orient K e) (nf : ¬ Origin L f) (ef : sx_quiet L e f) (x : X) :
    ∃ k, ¬ Origin L k ∧ sx_quiet L k x := by
  obtain ⟨a,⟨D,d,xa⟩,al⟩ := rot x
  have br := Transport.links d
  obtain ⟨k,kf⟩ := br.right f
  refine ⟨k,fun z => nf ((br.origin kf).mp z),sn_move_quiet br.flip kf xa ?_⟩
  intro t rt hit
  have na : ¬ Origin L a := fun z => z t hit
  have ae := sc_orbit ho ax rot na ne (total_aligned_flip al)
  have same : Same L e o f :=
    fun c rc => ⟨fun h => (ho c h).elim,fun h => (ef c rc h).elim⟩
  have af : sx_quiet L a f :=
    fun j rj h => ho j (((cm_partner_same ae o f).mp same j rj).mpr h)
  exact sc_reverse ho ax rot nf af t rt hit

/-- Move the first point to the origin to obtain a common line. -/
theorem tr_join_line (ho : Origin L o) (ne : ¬ Origin L e) (ax : AxisOrbit K e o)
    (rot : Orient K e) (p : Generation.Parallel L M) (oe : M o e)
    (nf : ¬ Origin L f) (ef : sx_quiet L e f) (x y : X) :
    ∃ k, ¬ Origin L k ∧ Same L k x y := by
  obtain ⟨_,m,ox⟩ := rl_translate ho ne ax rot p oe x
  obtain ⟨z,zy⟩ := m.onto y
  obtain ⟨k,nk,kz⟩ := tr_perp ho ne ax rot nf ef z
  exact ⟨k,nk,(m.compare nk ox zy).mp
    (fun c rc => ⟨fun h => (ho c h).elim,fun h => (kz c rc h).elim⟩)⟩

end

/-! ## ReturnTransMeet -/
section
open NativeIncidencePlane (Origin Radial)
variable {X : Type} {K : X → X → X → Prop}
variable {e f o a b d h i k m x y z w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open NativeIncidencePlane (Same)
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
local notation "L" => Links K

/-- Resolve a contact on any live direction by moving it to the
    reference direction and transporting the result back. -/
theorem tr_test (ho : Origin L o) (ne : ¬ Origin L e) (ax : AxisOrbit K e o)
    (rot : Orient K e)
    (test : ∀ z, (∃ t, Radial L e t ∧ L z t) ∨ sx_quiet L e z)
    (nk : ¬ Origin L k) (x : X) :
    (∃ t, Radial L k t ∧ L x t) ∨ sx_quiet L k x := by
  obtain ⟨y,⟨D,d,ky⟩,al⟩ := rot k
  have br := Transport.links d
  obtain ⟨z,xz⟩ := br.left x
  have py := sc_at ho ax (fun h => nk ((br.origin ky).mpr h)) al
  rcases test z with ⟨t,rt,zt⟩|quiet
  · have pt := sc_at ho ax (fun h => h _ (links_swap zt))
      (show Aligned L e t from ⟨t,rt,fun _ => Iff.rfl⟩)
    obtain ⟨v,vt,_,rv⟩ := br.flip.ray ky (ax.2 y t py pt)
    exact .inl ⟨v,rv,(br.edge xz vt).mpr zt⟩
  obtain ⟨i,oi⟩ := br.left o
  have oo : D o o := ax.pin ne ((br.origin oi).mp ho) ▸ oi
  have ez : Same L e o z :=
    fun t rt => ⟨fun h => (ho t h).elim,fun h => (quiet t rt h).elim⟩
  have kx := br.flip.same ky oo xz ((cm_partner_same py o z).mpr ez)
  exact .inr fun t rt h => ho t ((kx t rt).mpr h)

/-- On translating the selected row to the origin, every class of
    the k projection admits a representative on the reference axis.
    Translation back yields the required intersection. -/
theorem tr_meet (ho : Origin L o) (ne : ¬ Origin L e) (ax : AxisOrbit K e o)
    (rot : Orient K e) (p : Generation.Parallel L M) (oe : M o e)
    (nf : ¬ Origin L f) (ef : sx_quiet L e f)
    (test : ∀ z, (∃ t, Radial L e t ∧ L z t) ∨ sx_quiet L e z)
    (nk : ¬ Origin L k) (hit : ∃ t, Radial L e t ∧ L k t) (uf : L u f) (x : X) :
    ∃ w, L w f ∧ Same L k x w := by
  obtain ⟨T,q,ou⟩ := rl_translate ho ne ax rot p oe u
  obtain ⟨y,yx⟩ := q.onto x
  have finish {a : X} (fa : Same L f o a) (ya : Same L k y a) :
      ∃ w, L w f ∧ Same L k x w := by
    obtain ⟨w,aw⟩ := q.total a
    have uw := (q.compare nf ou aw).mp fa
    exact ⟨w,(uw f (.inl rfl)).mp uf,(q.compare nk yx aw).mp ya⟩
  rcases tr_test ho ne ax rot test nk y with ⟨b,rb,yb⟩|quiet
  · obtain ⟨t,rt,kt⟩ := hit
    have nb : ¬ Origin L b := fun h => h _ (links_swap yb)
    have pb := sc_orbit ho ax rot nk nb (show Aligned L k b from ⟨b,rb,fun _ => Iff.rfl⟩)
    obtain ⟨_,_,m,kb⟩ := id pb
    obtain ⟨v,tv⟩ := m.2.1.1 t
    obtain ⟨a,ra,row⟩ := (m.2.1.2.2 tv e).mp ⟨t,rt,fun _ => Iff.rfl⟩
    have ab := (row b).mpr (links_swap ((m.link kb tv).mp kt))
    have pa := sc_at ho ax (fun h => h _ ab)
      (show Aligned L e a from ⟨a,ra,fun _ => Iff.rfl⟩)
    have ex : Same L e o f :=
      fun z rz => ⟨fun h => (ho z h).elim,fun h => (ef z rz h).elim⟩
    have af := (cm_partner_same pa o f).mpr ex
    have off := sc_reverse ho ax rot nf (x:=a) (fun z rz h => ho z ((af z rz).mpr h))
    exact finish (fun z rz => ⟨fun h => (ho z h).elim,fun h => (off z rz h).elim⟩)
      ((cm_partner_same pb y a).mp (rb_shift_meet (fun _ _ => links_swap) yb ab))
  exact finish ident (fun z rz => ⟨fun h => (quiet z rz h).elim,fun h => (ho z h).elim⟩)

end

/-! ## ReturnGrowFoot -/
section
open NativeIncidencePlane (Origin Radial)
variable {X : Type} {K : X → X → X → Prop}
variable {e f o a b h k m x z w v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open NativeIncidencePlane (Same)
open ScriptSign
local notation "L" => Links K

/-- If k meets the axis, every k projection has a representative
    on that axis. This uses no survival of a transverse contact. -/
theorem gr_foot (ho : Origin L o) (ne : ¬ Origin L e) (ax : AxisOrbit K e o)
    (rot : Orient K e) (nf : ¬ Origin L f) (ef : sx_quiet L e f)
    (test : ∀ z, (∃ t, Radial L e t ∧ L z t) ∨ sx_quiet L e z)
    (nk : ¬ Origin L k) (hit : ∃ t, Radial L e t ∧ L k t) (x : X) :
    ∃ w, Same L f o w ∧ Same L k x w := by
  have finish {a : X} (fa : Same L f o a) (xa : Same L k x a) :
      ∃ w, Same L f o w ∧ Same L k x w := ⟨a,fa,xa⟩
  rcases tr_test ho ne ax rot test nk x with ⟨b,rb,yb⟩|quiet
  · obtain ⟨t,rt,kt⟩ := hit
    have nb : ¬ Origin L b := fun h => h _ (links_swap yb)
    have pb := sc_orbit ho ax rot nk nb (show Aligned L k b from ⟨b,rb,fun _ => Iff.rfl⟩)
    obtain ⟨_,_,m,kb⟩ := id pb
    obtain ⟨v,tv⟩ := m.2.1.1 t
    obtain ⟨a,ra,row⟩ := (m.2.1.2.2 tv e).mp ⟨t,rt,fun _ => Iff.rfl⟩
    have ab := (row b).mpr (links_swap ((m.link kb tv).mp kt))
    have pa := sc_at ho ax (fun h => h _ ab)
      (show Aligned L e a from ⟨a,ra,fun _ => Iff.rfl⟩)
    have ex : Same L e o f :=
      fun z rz => ⟨fun h => (ho z h).elim,fun h => (ef z rz h).elim⟩
    have af := (cm_partner_same pa o f).mpr ex
    have off := sc_reverse ho ax rot nf (x:=a) (fun z rz h => ho z ((af z rz).mpr h))
    exact finish (fun z rz => ⟨fun h => (ho z h).elim,fun h => (off z rz h).elim⟩)
      ((cm_partner_same pb x a).mp (rb_shift_meet (fun _ _ => links_swap) yb ab))
  exact finish ident (fun z rz => ⟨fun h => (quiet z rz h).elim,fun h => (ho z h).elim⟩)

end

/-! ## ReturnTransShorten -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {K : X → X → X → Prop}
variable {e f o a b c d h k m x y z u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
local notation "L" => Links K

/-- If a live point on the axis is quiet there, transport every
    contact of the reference to that point to obtain a contradiction. -/
theorem tr_away (ho : Origin L o) (ax : AxisOrbit K e o)
    (self : ¬ sx_quiet L e e) (nf : ¬ Origin L f) (ef : sx_quiet L e f) :
    ¬ Aligned L e f := by
  intro al
  obtain ⟨_,_,m,move⟩ := sc_at ho ax nf al
  apply self
  intro t rt et
  obtain ⟨u,tu⟩ := m.2.1.1 t
  obtain ⟨v,rv,row⟩ := (m.2.1.2.2 tu e).mp ⟨t,rt,fun _ => Iff.rfl⟩
  exact ef v rv (links_swap ((row f).mpr (links_swap ((m.link move tu).mp et))))

/-- Reciprocity and the contact at the reference force any returning
    layer to include the endpoints of all two-step quiet paths. -/
theorem tr_shorten (ho : Origin L o) (ne : ¬ Origin L e) (ax : AxisOrbit K e o)
    (rot : Orient K e) (ret : sx_return L e) (self : ¬ sx_quiet L e e)
    (nf : ¬ Origin L f) (ef : sx_quiet L e f) (fz : sx_quiet L f z) :
    Aligned L e z := by
  have back := sc_reverse ho ax rot nf ef
  obtain ⟨S,k,_,all⟩ := ret
  have run := k (fun U => U f ∨ ∀ y, sx_quiet L f y → U y) (.inl ef) (by
    rintro U (u|u)
    · exact .inr fun y fy => ⟨f,nf,u,fy⟩
    exact .inl ⟨e,ne,u e back,ef⟩)
  exact all z ((run.resolve_left (fun h => tr_away ho ax self nf ef (all f h))) z fz)

/-- Move the starting point to the reference axis and pull the
    shortened path back. No parallel shift is needed. -/
theorem tr_local (ho : Origin L o) (ne : ¬ Origin L e) (ax : AxisOrbit K e o)
    (rot : Orient K e) (ret : sx_return L e) (self : ¬ sx_quiet L e e)
    (nx : ¬ Origin L x) (ny : ¬ Origin L y)
    (xy : sx_quiet L x y) (yz : sx_quiet L y z) : Aligned L x z := by
  obtain ⟨a,⟨D,d,xa⟩,ea⟩ := rot x
  have g := Transport.links d
  obtain ⟨b,yb⟩ := g.left y
  obtain ⟨c,zc⟩ := g.left z
  have na := fun zero => nx ((g.origin xa).mpr zero)
  have nb := fun zero => ny ((g.origin yb).mpr zero)
  obtain ⟨_,_,p,m⟩ := sc_at ho ax na ea
  have al (u : X) : Aligned L e u → Aligned L a u :=
    fun h => total_on_axis (linked_reverse p) m h
  have ab := sn_move_quiet g xa yb xy
  have eb : sx_quiet L e b := by
    intro t rt hit
    obtain ⟨u,ru,row⟩ := al t ⟨t,rt,fun _ => Iff.rfl⟩
    exact ab u ru (links_swap ((row b).mpr (links_swap hit)))
  exact four_aligned g.flip xa zc
    (al c (tr_shorten ho ne ax rot ret self nb eb (sn_move_quiet g yb zc yz)))

end

/-! ## ReturnTransDetect -/
section
open NativeIncidencePlane (Origin Radial)
variable {X : Type} {K : X → X → X → Prop}
variable {e f o h k z w t : X}
open OrbitTest
open RayCycle Temperature Ordered
open NativeIncidencePlane (Same)
open ScriptSign
variable {M : X → X → Prop}
local notation "L" => Links K

/-- Two directions are enough to detect silence whenever one is
    transverse and the other has a contact on the reference axis. -/
theorem tr_detect (ho : Origin L o) (ne : ¬ Origin L e) (ax : AxisOrbit K e o)
    (rot : Orient K e) (ret : sx_return L e) (self : ¬ sx_quiet L e e)
    (nf : ¬ Origin L f) (ef : sx_quiet L e f) (nk : ¬ Origin L k)
    (hit : ∃ t, Radial L e t ∧ L k t) : Detects L f k := by
  intro z off w zw
  have nz : ¬ Origin L z := fun h => h w zw
  have fz : sx_quiet L f z := fun t r => off t (.inl r)
  have kz : sx_quiet L k z := fun t r => off t (.inr r)
  have fk := tr_local ho ne ax rot ret self nf nz fz (sc_reverse ho ax rot nz kz)
  have relation := sc_orbit ho ax rot nf nk fk
  have fe := sc_reverse ho ax rot nf ef
  have low : Same L f o e := fun t r =>
    ⟨fun h => (ho t h).elim,fun h => (fe t r h).elim⟩
  have ke : sx_quiet L k e := fun t r et =>
    ho t (((cm_partner_same relation o e).mpr low t r).mpr et)
  obtain ⟨t,rt,kt⟩ := hit
  exact sc_reverse ho ax rot ne ke t rt kt

/-- If one point were fixed up to rows, its perpendicular would be
    perpendicular to the displaced origin as well. -/
theorem tr_fixed (ho : Origin L o) (ne : ¬ Origin L e) (ax : AxisOrbit K e o)
    (rot : Orient K e) (ret : sx_return L e) (self : ¬ sx_quiet L e e)
    (p : Generation.Parallel L M) (oe : M o e) (nf : ¬ Origin L f)
    (ef : sx_quiet L e f) (wf : L w f) (wz : M w z) (same : SameRow L w z) :
    False := by
  obtain ⟨k,nk,kw⟩ := tr_perp ho ne ax rot nf ef w
  have low : Same L k o w := fun t r =>
    ⟨fun h => (ho t h).elim,fun h => (kw t r h).elim⟩
  have high := (p.compare nk oe wz).mp low
  have ke : sx_quiet L k e :=
    fun t r et => kw t r ((same t).mpr ((high t r).mp et))
  have ew := tr_local ho ne ax rot ret self ne nk (sc_reverse ho ax rot ne ke) kw
  obtain ⟨t,r,row⟩ := ew
  exact ef t r (links_swap ((row f).mpr wf))

end

/-! ## ReturnGrowIntersection -/
section
open NativeIncidencePlane (Origin Radial)
variable {X : Type} {K : X → X → X → Prop}
variable {e f o h k x y z w t : X}
open OrbitTest
open RayCycle Temperature Ordered
open NativeIncidencePlane (Same)
open ScriptSign
variable {M : X → X → Prop}
local notation "L" => Links K

/-- One displaced point whose line meets the reference axis gives
    an actual stationary point. Only the axis needs unique names. -/
theorem gr_fixed (ho : Origin L o) (ne : ¬ Origin L e) (ax : AxisOrbit K e o)
    (rot : Orient K e) (ret : sx_return L e) (self : ¬ sx_quiet L e e)
    (p : Generation.Parallel L M) (oe : M o e)
    (test : ∀ z, (∃ t, Radial L e t ∧ L z t) ∨ sx_quiet L e z)
    (nf : ¬ Origin L f) (ef : sx_quiet L e f) (nk : ¬ Origin L k)
    (hit : ∃ t, Radial L e t ∧ L k t) (xy : M x y) (s : Same L k x y) :
    ∃ w, Radial L e w ∧ M w w := by
  obtain ⟨w,fw,r⟩ := gr_foot ho ne ax rot nf ef test nk hit x
  obtain ⟨z,wz⟩ := p.total w
  have low := (p.compare nk xy wz).mp r
  have wk : Same L k w z := link (flip r) (link s low)
  have fe := sc_reverse ho ax rot nf ef
  have base : Same L f o e :=
    fun t rt => ⟨fun h => (ho t h).elim,fun h => (fe t rt h).elim⟩
  have high : Same L f w z := link (flip fw) (link base ((p.compare nf oe wz).mp fw))
  obtain ⟨_,move,mw⟩ := rl_translate ho ne ax rot p oe w
  have same := detects_row (tr_detect ho ne ax rot ret self nf ef nk hit)
    (fun _ _ => links_swap) ho nf nk move mw high wk
  have al := tr_shorten ho ne ax rot ret self nf ef
    (z:=w) (fun t rt h => ho t ((fw t rt).mpr h))
  have fixed : M w w := ax.regular ne ho al same ▸ wz
  obtain ⟨t,rt,row⟩ := al
  exact ⟨w,(ax.regular ne ho ⟨t,rt,fun _ => Iff.rfl⟩ row).symm ▸ rt,fixed⟩

/-- Construct either a point where the motion stops or preservation
    of the chosen transverse comparison for this step. -/
theorem gr_split (ho : Origin L o) (ne : ¬ Origin L e) (ax : AxisOrbit K e o)
    (rot : Orient K e) (ret : sx_return L e) (self : ¬ sx_quiet L e e)
    (p : Generation.Parallel L M) (oe : M o e)
    (test : ∀ z, (∃ t, Radial L e t ∧ L z t) ∨ sx_quiet L e z)
    (nf : ¬ Origin L f) (ef : sx_quiet L e f) (xy : M x y) :
    (∃ w, Radial L e w ∧ M w w) ∨ Same L f x y := by
  obtain ⟨k,nk,s⟩ := tr_join_line ho ne ax rot p oe nf ef x y
  rcases test k with hit|quiet
  · exact .inl (gr_fixed ho ne ax rot ret self p oe test nf ef nk hit xy s)
  have al := tr_local ho ne ax rot ret self nf ne (sc_reverse ho ax rot nf ef) quiet
  exact .inr ((cm_partner_same (sc_orbit ho ax rot nf nk al) x y).mp s)

end

/-! ## ReturnGrowDichotomy -/
section
open NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a h k x y z w t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}

/-- The quiet axis and the paired motions decide whether the original
    displacement stops somewhere on the reference axis or carries
    a transverse contact. There is no crossed comparison in this proof. -/
theorem gr_step_or (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (loc : ct_axis Q e o)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y) :
    (∃ x, Radial Q e x ∧ M x x) ∨ tr_step Q e o M := by
  have zero := ex_origin sym step loc.1 (fun _ r => ct_partner loc r) turn
  have ne := ex_live_e sym step
  have ax := gr_axes sym zero ne loc
  have s := sx_graph sym zero ne
  have rot := gr_orient s turn
  have z := (s.origin o).mp zero
  have self : ¬ sx_quiet Q e e := fun q => zero e (((ex_contact sym step loc.1).2 _ _ step.2.1).mpr q)
  obtain ⟨a,ae⟩ := (ex_contact sym step loc.1).1
  obtain ⟨f,nf,ef⟩ := sx_live ne loc.1
  have live : ¬ Origin (Links (sx_edges Q e o)) f := fun h => nf ((s.origin f).mpr h)
  obtain ⟨x,xf⟩ := tr_filled z ax rot ((s _ _).mp (sym _ _ ae)) live
  obtain ⟨y,xy⟩ := step.1.total x
  have test (k : X) : (∃ t, Radial (Links (sx_edges Q e o)) e t ∧
      Links (sx_edges Q e o) k t) ∨ sx_quiet (Links (sx_edges Q e o)) e k :=
    (ex_decide sym step loc.1 k).imp (fun ⟨t,r,h⟩ =>
      ⟨t,(s.radial _ _).mp r,(s _ _).mp h⟩) (sc_transfer s).mp
  rcases gr_split z (fun h => ne ((s.origin e).mpr h)) ax rot (tr_layers s loc.1)
      (fun q => self ((sc_transfer s).mpr q)) (parallel_under s step.1) step.2.1 test
      live ((sc_transfer s).mp ef) xy with ⟨w,r,ww⟩|same
  · exact .inl ⟨w,(s.radial e w).mpr r,ww⟩
  exact .inr ⟨step.1,step.2.1,⟨f,x,y,ef,xy,(s _ _).mpr xf,
    (s _ _).mpr ((same f (.inl rfl)).mp xf)⟩,step.2.2⟩

/-- A bare step with no stationary axial point yields the old geometric
    contact test, before any commutativity test or arithmetic. -/
theorem gr_step (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (loc : ct_axis Q e o)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (more : ∀ x, Radial Q e x → ¬ M x x) : tr_step Q e o M :=
  (gr_step_or sym step loc turn).resolve_left fun ⟨x,r,h⟩ => more x r h

end

/-! ## ReturnTransSlide -/
section
open NativeIncidencePlane (Origin Radial)
variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o k x y z w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open NativeIncidencePlane (Same)
open ScriptSign
variable {M : X → X → Prop}
local notation "L" => Links K

/-- A displaced point and its image have a common line. If that line
    crosses the occupied transverse row it would give a fixed point.
    Therefore every displacement is parallel to the reference axis. -/
theorem tr_slide (ho : Origin L o) (ne : ¬ Origin L e) (ax : AxisOrbit K e o)
    (rot : Orient K e) (ret : sx_return L e) (self : ¬ sx_quiet L e e)
    (p : Generation.Parallel L M) (oe : M o e)
    (test : ∀ z, (∃ t, Radial L e t ∧ L z t) ∨ sx_quiet L e z)
    (ef : sx_quiet L e f) (uv : M u v) (uf : L u f) (vf : L v f) : Slide L f M := by
  have nf : ¬ Origin L f := fun z => z u (links_swap uf)
  refine ⟨p,?_⟩
  intro x y xy
  obtain ⟨k,nk,s⟩ := tr_join_line ho ne ax rot p oe nf ef x y
  rcases test k with hit|quiet
  · obtain ⟨w,wf,r⟩ := tr_meet ho ne ax rot p oe nf ef test nk hit uf x
    obtain ⟨z,wz⟩ := p.total w
    have low := (p.compare nk xy wz).mp r
    have wk : Same L k w z := link (flip r) (link s low)
    have zf := (rb_shift_row (fun _ _ => links_swap) p
      (fun _ => ⟨u,v,uv,uf,vf⟩) wz).mp wf
    have high := rb_shift_meet (Q:=L) (fun _ _ => links_swap) wf zf
    obtain ⟨_,move,mw⟩ := rl_translate ho ne ax rot p oe w
    have same := detects_row (tr_detect ho ne ax rot ret self nf ef nk hit)
      (fun _ _ => links_swap) ho nf nk move mw high wk
    exact (tr_fixed ho ne ax rot ret self p oe nf ef wf wz same).elim
  have al := tr_local ho ne ax rot ret self nf ne (sc_reverse ho ax rot nf ef) quiet
  exact (cm_partner_same (sc_orbit ho ax rot nf nk al) x y).mp s

/-- The very same motion preserves the full pencil of every live
    transverse point, including the ones never used as witnesses. -/
theorem tr_every (ho : Origin L o) (ne : ¬ Origin L e) (ax : AxisOrbit K e o)
    (rot : Orient K e) (ret : sx_return L e) (self : ¬ sx_quiet L e e)
    (p : Generation.Parallel L M) (oe : M o e)
    (test : ∀ z, (∃ t, Radial L e t ∧ L z t) ∨ sx_quiet L e z)
    (ef : sx_quiet L e f) (uv : M u v) (uf : L u f) (vf : L v f)
    (nk : ¬ Origin L k) (ek : sx_quiet L e k) : Slide L k M := by
  have nf : ¬ Origin L f := fun z => z u (links_swap uf)
  have al := tr_local ho ne ax rot ret self nf ne (sc_reverse ho ax rot nf ef) ek
  have g := tr_slide ho ne ax rot ret self p oe test ef uv uf vf
  exact ⟨p,fun {x y} xy => (cm_partner_same (sc_orbit ho ax rot nf nk al) x y).mpr (g.along xy)⟩

end

/-! ## ReturnGrowTurnJoint -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a d k x y z w u v : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}

theorem gr_turn_slides (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (step : tr_step Q e o M) (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (ax : AxisOrbit (sx_edges Q e o) e o) (r : sx_return Q e)
    (nk : ¬ Origin Q k) (ek : sx_quiet Q e k) : Slide Q k M := by
  have ne := tr_live sym zero step
  have s := sx_graph sym zero ne
  have rot := gr_orient s turn
  have f := tr_move s step
  have sy : ∀ x y, Links (sx_edges Q e o) x y → Links (sx_edges Q e o) y x :=
    fun _ _ => links_swap
  have z := (s.origin o).mp zero
  obtain ⟨u,v,w,q,vw,vu,wu⟩ := f.2.2.1
  have d := tr_every z (tr_live sy z f) ax rot (tr_layers s r)
    (tr_self sy z f) f.1 f.2.1 (tr_resolve sy z f) q vw vu wu
    (fun a => nk ((s.origin _).mpr a)) ((sc_transfer s).mp ek)
  exact bn_move_slide s.reverse d

theorem gr_turn_step (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (step : tr_step Q e o M) (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (ax : AxisOrbit (sx_edges Q e o) e o) (r : sx_return Q e) : sx_step Q e o := by
  obtain ⟨a,ao,ae⟩ := tr_calibrate zero step
  exact ⟨M,a,step.1,ao,step.2.1,ae,fun _ q n _ _ xy =>
    (gr_turn_slides sym zero step turn ax r n q).along xy⟩

end

/-! ## ReturnUniformCorrect -/
section
open NativeIncidencePlane (Origin Radial)
variable {X : Type} {K : X → X → X → Prop}
variable {e f o b d h m x y z w t : X}
open OrbitTest
open RayCycle Temperature Ordered
open NativeIncidencePlane (Same)
open ScriptSign
variable {M : X → X → Prop}
variable {U V : X → X → Prop}
local notation "L" => Links K

/-- Compensate a potential change of scale by a centered motion.
    Only the input to M is changed. The correcting action carries
    the reference origin to itself and realizes a transverse contact. -/
theorem uf_compensate (ho : Origin L o) (ne : ¬ Origin L e)
    (ax : AxisOrbit K e o) (rot : Orient K e)
    (test : ∀ z, (∃ t, Radial L e t ∧ L z t) ∨ sx_quiet L e z)
    (m : Generation.Parallel L M) (oe : M o e)
    (nf : ¬ Origin L f) (ef : sx_quiet L e f) (xf : L x f) :
    ∃ U V y, LinkedPair K U V ∧ U o o ∧ Chain U M x y ∧ L y f := by
  obtain ⟨b,bx⟩ := m.onto x
  have pos : ¬ sx_quiet L f b := by
    intro q
    have s : Same L f o b :=
      fun t r => ⟨fun h => (ho t h).elim,fun h => (q t r h).elim⟩
    exact sc_reverse ho ax rot nf ef f (.inl rfl)
      (((m.compare nf oe bx).mp s f (.inl rfl)).mpr xf)
  obtain ⟨t,r,bt⟩ := (tr_test ho ne ax rot test nf b).resolve_right pos
  have nt : ¬ Origin L t := fun h => h _ (links_swap bt)
  have p := sc_orbit ho ax rot nf nt ⟨t,r,fun _ => Iff.rfl⟩
  obtain ⟨V,U,d,ft⟩ := id p
  obtain ⟨z,xz⟩ := d.2.1.1 x
  obtain ⟨y,zy⟩ := m.total z
  have zt := (d.swap.link xz ft).mp xf
  have bz := (cm_partner_same p b z).mp (rb_shift_meet (fun _ _ => links_swap) bt zt)
  obtain ⟨w,ow⟩ := d.2.1.1 o
  have oo : U o o := ax.pin ne ((d.swap.zero ow).mp ho) ▸ ow
  exact ⟨U,V,y,d.swap,oo,⟨z,xz,zy⟩,((m.compare nf bx zy).mp bz f (.inl rfl)).mp xf⟩

end

/-! ## IntrinsicRowsCoordinates -/
section
open NativeIncidencePlane (Origin Radial)
variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b d i j k l x y z w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open NativeIncidencePlane (Same)
open ScriptSign
variable {D : X → X → Prop}
local notation "L" => Links K

theorem ir_axis_eq (ho : Origin L o) (ax : AxisOrbit K e o)
    (pt : Partner K e t) (et : L e t) (ra : Radial L e a) (rb : Radial L e b)
    (same : Same L e a b) : a=b := by
  rcases ax.1 a ⟨_,ra,fun _ => Iff.rfl⟩ with eq|pa
  · subst a
    rcases ax.1 b ⟨_,rb,fun _ => Iff.rfl⟩ with eq|pb
    · exact eq.symm
    obtain ⟨u,pu,bu⟩ := sx_hits pt et pb
    exact (ho u ((same u (ax.2 _ _ (pair_self K e) pu)).mpr bu)).elim
  obtain ⟨u,pu,au⟩ := sx_hits pt et pa
  have bu := (same u (ax.2 _ _ (pair_self K e) pu)).mp au
  have pb := sc_at ho ax (fun z => z u bu) ⟨_,rb,fun _ => Iff.rfl⟩
  exact (ax.2 a b pa pb).resolve_right fun no => no ⟨u,au,bu⟩

/-- Use a turn to read both coordinates on the same radial
    set. The coordinate witness is relational throughout. -/
def ir_coord (Q D : X → X → Prop) (e x : X) (p : X × X) :=
  Radial Q e p.1 ∧ Radial Q e p.2 ∧ Same Q e x p.1 ∧
    ∃ y, D x y ∧ Same Q e y p.2

theorem ir_coordinates (ho : Origin L o) (ax : AxisOrbit K e o)
    (pt : Partner K e t) (et : L e t) (fb : D f b) (d : Bridge L L D)
    (pb : Partner K e b) (sep : rl_detect L e f)
    (cov : ∀ x, ∃ a, Radial L e a ∧ Same L e x a) :
    (∀ x, ∃ p, ir_coord L D e x p) ∧
      ∀ x y p q, ir_coord L D e x p → ir_coord L D e y q → (SameRow L x y ↔ p=q) := by
  constructor
  · intro x
    obtain ⟨u,xu⟩ := d.left x
    obtain ⟨v,rv,xv⟩ := cov x
    obtain ⟨w,rw,uw⟩ := cov u
    exact ⟨(v,w),rv,rw,xv,u,xu,uw⟩
  rintro x y ⟨i,j⟩ ⟨k,l⟩ ⟨ri,rj,xi,u,xu,uj⟩ ⟨rk,rl,yk,v,yv,vl⟩
  constructor
  · intro row
    have xy : Same L f x y := fun t _ => row t
    have uv := (cm_partner_same pb u v).mp (d.same fb xu yv xy)
    have ik : i=k := ir_axis_eq ho ax pt et ri rk (fun t r =>
      (xi t r).symm.trans ((row t).trans (yk t r)))
    have jl : j=l := ir_axis_eq ho ax pt et rj rl (fun t r =>
      (uj t r).symm.trans ((uv t r).trans (vl t r)))
    cases ik
    cases jl
    rfl
  rintro eq
  cases eq
  apply sep x y (fun t r => (xi t r).trans (yk t r).symm)
  exact d.flip.same fb xu yv ((cm_partner_same pb u v).mpr
    (fun t r => (uj t r).trans (vl t r).symm))

end

/-! ## IntrinsicRowsNames -/
section
variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e x : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}

theorem ir_move_coord (s : Equivalent Q (Links K)) (x : X) (p : X × X) :
    ir_coord Q D e x p ↔ ir_coord (Links K) D e x p :=
  and_congr (s.radial _ _) (and_congr (s.radial _ _) (and_congr (s.same _ _ _)
    (exists_congr fun _ => and_congr Iff.rfl (s.same _ _ _))))

end

/-! ## IntrinsicRowsSpace -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e d h x y u v : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}

/-- Only occupied codes. No representative of a row is chosen. -/
def ir_space (Q D : X → X → Prop) (e : X) :=
  {p : X × X // ∃ x, ir_coord Q D e x p}

def ir_graph (Q D : X → X → Prop) (e : X) (p q : ir_space Q D e) :=
  ∃ x y, ir_coord Q D e x p.val ∧ ir_coord Q D e y q.val ∧ Q x y

theorem ir_bridge (sym : ∀ x y, Q x y → Q y x)
    (cov : ∀ x, ∃ p, ir_coord Q D e x p)
    (eq : ∀ x y p q, ir_coord Q D e x p → ir_coord Q D e y q → (SameRow Q x y ↔ p=q)) :
    Bridge Q (ir_graph Q D e) (fun x p => ir_coord Q D e x p.val) := by
  constructor
  · intro x
    obtain ⟨p,h⟩ := cov x
    exact ⟨⟨p,x,h⟩,h⟩
  · exact fun p => p.property
  intro x y p q xp yq
  constructor
  · exact fun h => ⟨x,y,xp,yq,h⟩
  rintro ⟨u,v,up,vq,uv⟩
  have ux := (eq _ _ _ _ up xp).mpr rfl
  have vy := (eq _ _ _ _ vq yq).mpr rfl
  exact sym _ _ ((vy x).mp (sym _ _ ((ux v).mp uv)))

theorem ir_unique (sym : ∀ x y, Q x y → Q y x)
    (cov : ∀ x, ∃ p, ir_coord Q D e x p)
    (eq : ∀ x y p q, ir_coord Q D e x p → ir_coord Q D e y q → (SameRow Q x y ↔ p=q)) :
    ∀ p q, SameRow (ir_graph Q D e) p q → p=q := by
  have d := ir_bridge sym cov eq
  intro p q row
  obtain ⟨x,xp⟩ := d.right p
  obtain ⟨y,yq⟩ := d.right q
  have pq : p.val=q.val := (eq _ _ _ _ xp yq).mp ((ir_push_row d xp yq).mpr row)
  cases p
  cases q
  cases pq
  rfl

end

/-! ## ReturnGrowTurnFrame -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k m x y z w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open NativeIncidencePlane (Same)
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
local notation "L" => Links K

theorem gr_exchange (g : br_base K e f o)
    (ne : ¬ Origin L e) (ho : Origin L o) (ax : AxisOrbit K e o)
    (joint : rl_detect L e f) (rot : Orient K e)
    (one : ∃ b U, Coupled K U ∧ U f b ∧ Aligned L e b) :
    ∃ i D, Partner K f i ∧ gr_setup K e i o D := by
  have cov := ax.1
  have ad := g.1
  obtain ⟨_,sl,oe⟩ := g.2.2
  have nf := fun (h : Origin L f) => ne (fun t q => ho t
    ((sl.along oe t (.inr (fun ⟨z,r,_⟩ => h z r))).mpr q))
  obtain ⟨b,U,n,fb,ab⟩ := one
  have pb := (cov b ab).resolve_left (fun eq => nf ((n.bridge.origin fb).mpr (eq.symm ▸ ho)))
  obtain ⟨i,ie⟩ := n.2.1 e
  have pi : Partner K f i := total_orbit_transfer (g.2.1 _ n) fb ie pb (pair_self K e)
  let D := Reverse U
  have c : Coupled K D := cm_reverse n
  have ei : D e i := ie
  obtain ⟨j,ij⟩ := c.1 i
  obtain ⟨k,ok⟩ := c.1 o
  have ko := ax.pin ne ((c.bridge.origin ok).mp ho)
  have oo : D o o := ko ▸ ok
  have low (z : X) : Same L i o z ↔ Aligned L e z := by
    constructor
    · intro h
      obtain ⟨a,p⟩ := ad z
      have quiet : Same L f a o := by
        intro t rt
        refine ⟨?_,fun hit => (ho t hit).elim⟩
        intro hit
        have pa := (cov a ⟨a,p.1,fun _ => Iff.rfl⟩).resolve_left (fun eq => ho t (eq ▸ hit))
        exact (bn_cross ho g ⟨t,rt,fun _ => Iff.rfl⟩ pa (links_swap hit)).elim
      exact ⟨a,p.1,joint a z (axis_unit ne ho ax p) (link quiet ((cm_partner_same pi _ _).mp h))⟩
    intro al
    rcases cov z al with eq|pa
    · subst z
      exact ident
    apply (cm_partner_same pi _ _).mpr
    intro a ra
    exact ⟨fun h => (ho a h).elim,fun h => (bn_cross ho g ⟨a,ra,fun _ => Iff.rfl⟩ pa
      (links_swap h)).elim⟩
  have jlo : Same L i o j := by
    apply c.bridge.same ei oo ij
    intro a ra
    rcases cov a ⟨a,ra,fun _ => Iff.rfl⟩ with eq|pa
    · subst a
      exact ⟨fun h => (ho o h).elim,fun h => (ho i (links_swap h)).elim⟩
    exact ⟨fun h => (ho a h).elim,fun h => (bn_cross ho g pi.aligned pa h).elim⟩
  have pj := (cov j ((low j).mp jlo)).resolve_left (fun eq =>
    pi.live nf ((c.bridge.origin ij).mpr (eq.symm ▸ ho)))
  refine ⟨i,D,pi,ho,ne,cov,rot,c,ei,oo,low,?_,?_,_,⟨sl.toParallel,
    fun h => (cm_partner_same pi _ _).mpr (sl.along h)⟩,oe⟩
  · intro z
    obtain ⟨w,zw⟩ := c.1 z
    obtain ⟨_,_,m,ej⟩ := pj
    exact (bridge_pencil c.bridge ei oo zw).trans ((low w).trans
      ⟨fun a => four_aligned c.bridge.flip ij zw (total_on_axis (linked_reverse m) ej a),
       fun a => total_on_axis m ej (four_aligned c.bridge ij zw a)⟩)
  intro z
  obtain ⟨a,p⟩ := ad z
  exact ⟨a,⟨a,p.1,fun _ => Iff.rfl⟩,lr_read ho cov p⟩

theorem gr_detect (ho : Origin L o) (ne : ¬ Origin L e) (ax : AxisOrbit K e o)
    (pt : Partner K e t) (et : L e t)
    (rot : Orient K e) (reach : sx_reach L e f) : Detects L e f := by
  intro x off
  rcases reach x with ⟨z,rz,xz⟩|al
  · exact (off z (.inl rz) xz).elim
  have same : Same L f o x :=
    fun z rz => ⟨fun h => (ho z h).elim,fun h => (off z (.inr rz) h).elim⟩
  obtain ⟨b,⟨D,m,fb⟩,ab⟩ := rot f
  have d := Transport.links m
  obtain ⟨c,oc⟩ := d.left o
  have co := ax.pin ne ((d.origin oc).mp ho)
  subst c
  obtain ⟨y,xy⟩ := d.left x
  apply (d.origin xy).mpr
  have ay := four_aligned d fb xy al
  rcases ax.1 b ab with eq|pb
  · subst b
    have hf := (d.origin fb).mpr ho
    exact (d.origin xy).mp (fun z h => off z (.inr (.inr fun ⟨_,k,_⟩ => hf _ k)) h)
  obtain ⟨_,_,p,eb⟩ := id pb
  rcases ax.1 y (total_on_axis p eb ay) with eq|py
  · exact eq.symm ▸ ho
  obtain ⟨u,pu,yu⟩ := sx_hits pt et py
  have h := (cm_partner_same pb _ _).mp (d.same fb oc xy same)
  exact (ho u ((h _ (ax.2 _ _ (pair_self K e) pu)).mpr yu)).elim

theorem gr_distinguish (g : br_base K e f o) (ho : Origin L o) (live : ¬ Origin L e)
    (ax : AxisOrbit K e o) (rot : Orient K e) (det : Detects L e f) :
    rl_detect L e f := by
  obtain ⟨_,m,me⟩ := g.2.2
  have nf := fun (h : Origin L f) => live (fun t q => ho t
    ((m.along me t (.inr (fun ⟨z,r,_⟩ => h z r))).mpr q))
  intro x y u v
  obtain ⟨_,p,px⟩ := rl_translate ho live ax rot m.toParallel me x
  exact detects_row det (fun _ _ => links_swap) ho live nf p px u v

theorem gr_frame (g : br_base K e f o) (row : ConstantRow K o e)
    (ho : Origin L o) (thin : Thin L) (ax : AxisOrbit K e o) (ex : L e x)
    (rot : Orient K e) (det : Detects L e f)
    (one : ∃ b U, Coupled K U ∧ U f b ∧ Aligned L e b) :
    ∃ i, Partner K f i ∧ Trial K e i o ∧ Spine L e i o := by
  have ne : ¬ Origin L e := fun z => z _ ex
  have joint := gr_distinguish g ho ne ax rot det
  obtain ⟨_,pt,et⟩ := bn_probe g ho ax.1 ex
  obtain ⟨i,D,pi,h⟩ := gr_exchange g ne ho ax joint rot one
  have sep : rl_detect L e i := fun x y a b => joint x y a ((cm_partner_same pi x y).mp b)
  obtain ⟨ei,ie,_⟩ := gr_swap h
  have c := gr_coupled h sep et pt
  have w : Trial K e i o :=
    ⟨row,ho,ax,rot,_,g.2.1 _ c,ei,ie,fun _ _ _ _ _ => c.stable⟩
  obtain ⟨M,m,oe⟩ := g.2.2
  have sl := (br_slide pi).mp m
  have site := w.site ne thin sep sl oe g.1
  exact ⟨i,pi,w,site.spine sl oe ne⟩

theorem gr_spine (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o) (thin : Thin Q)
    (s : Equivalent Q (Links (sx_edges Q e o)))
    (ax : AxisOrbit (sx_edges Q e o) e o) (rot : Orient (sx_edges Q e o) e)
    (sl : Slide Q f M) (oe : M o e) (ao : M a o) (ae : Q a e) (reach : sx_reach Q e f)
    (one : ∃ b U, sc_turn Q U ∧ U f b ∧ Aligned Q e b) :
    ∃ i, Spine Q e i o ∧ Anchor Q e := by
  let A := sx_edges Q e o
  have ho := (s.origin o).mp zero
  have ne : ¬ Origin (Links A) e := fun z => z _ ((s _ _).mp (sym _ _ ae))
  have h := bn_move_slide s sl
  have cover := sx_reach_move s reach
  obtain ⟨t,pt,et⟩ := sx_contact ho ne ax h oe ao ((s _ _).mp ae) cover
  have g : br_base A e f o := by
    refine ⟨?_,fun _ => sx_keep s,_,h,oe⟩
    intro x
    obtain ⟨u,r,k⟩ := sx_project ho ax h oe pt et cover x
    exact sx_address r k
  have small : Thin (Links A) := fun {x y} row => thin
    (fun z => (s _ _).trans ((row z).trans (s _ _).symm))
  obtain ⟨b,U,r,fb,ab⟩ := one
  obtain ⟨i,fi,_,p⟩ := gr_frame g (sx_vertex zero) ho small ax et rot
    (gr_detect ho ne ax pt et rot cover) ⟨b,U,sc_coupled s r,fb,(aligned_change s _ _).mp ab⟩
  have q := spine_under s.reverse p
  have pre := q.predecessor (bn_move_slide s.reverse ((br_slide fi).mp h)) oe ao
  exact ⟨i,q,o,a,zero,pre.1,pre.2,ae⟩

theorem gr_rows (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (ne : ¬ Origin Q e) (ax : AxisOrbit (sx_edges Q e o) e o)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (nf : ¬ Origin Q f) (sl : Slide Q f M) (ao : M a o) (oe : M o e) (ae : Q a e)
    (reach : sx_reach Q e f) :
    ∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop),
      Bridge Q R G ∧ ∀ u v, SameRow R u v → u=v := by
  have s := sx_graph sym zero ne
  have rot := gr_orient s turn
  let A := sx_edges Q e o
  have ho := (s.origin o).mp zero
  have live : ¬ Origin (Links A) e := fun z => ne ((s.origin _).mpr z)
  have h := bn_move_slide s sl
  have cover := sx_reach_move s reach
  obtain ⟨t,pt,et⟩ := sx_contact ho live ax h oe ao ((s _ _).mp ae) cover
  have proj := sx_project ho ax h oe pt et cover
  have base : br_base A e f o := by
    refine ⟨?_,fun _ => sx_keep s,_,h,oe⟩
    intro x
    obtain ⟨u,ru,hx⟩ := proj x
    exact sx_address ru hx
  have sep := gr_distinguish base ho live ax rot (gr_detect ho live ax pt et rot cover)
  obtain ⟨b,⟨D,d,fb⟩,ab⟩ := rot f
  have br := Transport.links d
  have nb := fun z => nf ((s.origin _).mpr ((br.origin fb).mpr z))
  have pb := sc_at ho ax nb ab
  obtain ⟨total,eq⟩ := ir_coordinates ho ax pt et fb br pb sep proj
  have cov : ∀ x, ∃ p, ir_coord Q D e x p :=
    fun x => (total x).imp (fun p => (ir_move_coord s x p).mpr)
  have read : ∀ x y p q, ir_coord Q D e x p → ir_coord Q D e y q → (SameRow Q x y ↔ p=q) := by
    intro x y p q xp yq
    have move : SameRow Q x y ↔ SameRow (Links A) x y :=
      ⟨fun t z => (s _ _).symm.trans ((t z).trans (s _ _)),
       fun t z => (s _ _).trans ((t z).trans (s _ _).symm)⟩
    exact move.trans (eq _ _ _ _ ((ir_move_coord s x p).mp xp) ((ir_move_coord s y q).mp yq))
  exact ⟨_,_,_,ir_bridge sym cov read,ir_unique sym cov read⟩

end

/-! ## SymmetryCoreChart -/
section
open NativeIncidencePlane (Origin Radial)
variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i k l m x y z u t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}

theorem sc_local (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o) (ne : ¬ Origin Q e)
    (step : sx_step Q e o) (r : sx_return Q e) (s : Equivalent Q (Links K))
    (ax : AxisOrbit K e o) (rot : Orient K e) (nx : ¬ Origin Q x)
    (ny : ¬ Origin Q y) (xy : sx_quiet Q x y) (yz : sx_quiet Q y z) : Aligned Q x z := by
  obtain ⟨a,⟨D,d,xa⟩,ea⟩ := rot x
  have l := Transport.links d
  obtain ⟨b,yb⟩ := l.left y
  obtain ⟨c,zc⟩ := l.left z
  have g : Bridge Q Q D := ⟨l.left,l.right,fun m n =>
    (s _ _).trans ((l.edge m n).trans (s _ _).symm)⟩
  have na := fun zero => nx ((g.origin xa).mpr zero)
  have nb := fun zero => ny ((g.origin yb).mpr zero)
  obtain ⟨_,_,p,m⟩ := sc_at ((s.origin _).mp zero) ax (fun z => na ((s.origin _).mpr z)) ea
  have al (u : X) : Aligned Q e u → Aligned Q a u := fun h =>
    (aligned_change s _ _).mpr (total_on_axis (linked_reverse p) m ((aligned_change s _ _).mp h))
  have ab := sn_move_quiet g xa yb xy
  have eb : sx_quiet Q e b := by
    intro t rt hit
    obtain ⟨u,ru,row⟩ := al t ⟨_,rt,fun _ => Iff.rfl⟩
    exact ab u ru (sym _ _ ((row b).mpr (sym _ _ hit)))
  exact four_aligned g.flip xa zc
    (al _ (sx_shorten sym zero ne step r nb eb (sn_move_quiet g yb zc yz)))

theorem sc_reach (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o) (ne : ¬ Origin Q e)
    (step : sx_step Q e o) (r : sx_return Q e) (s : Equivalent Q (Links K))
    (ax : AxisOrbit K e o) (rot : Orient K e)
    (resolve : ∀ x, (∃ t, Radial Q e t ∧ Q x t) ∨ sx_quiet Q e x)
    (nf : ¬ Origin Q f) (ef : sx_quiet Q e f) : sx_reach Q e f :=
  fun x => (resolve x).imp id fun ex =>
    sc_local sym zero ne step r s ax rot nf ne (sx_reverse sym zero step ef nf).1 ex

theorem sc_spine (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o) (thin : Thin Q)
    (s : Equivalent Q (Links (sx_edges Q e o)))
    (ax : AxisOrbit (sx_edges Q e o) e o) (rot : RawOrient (sx_edges Q e o) e)
    (sl : Slide Q f M) (oe : M o e) (ao : M a o) (ae : Q a e) (reach : sx_reach Q e f) :
    ∃ i, Spine Q e i o ∧ Anchor Q e := by
  let A := sx_edges Q e o
  have ho := (s.origin o).mp zero
  have ne : ¬ Origin (Links A) e := fun z => z _ ((s _ _).mp (sym _ _ ae))
  have h := bn_move_slide s sl
  have cover := sx_reach_move s reach
  obtain ⟨t,pt,et⟩ := sx_contact ho ne ax h oe ao ((s _ _).mp ae) cover
  have g : br_base A e f o := by
    refine ⟨?_,fun _ => sx_keep s,_,h,oe⟩
    intro x
    obtain ⟨u,r,k⟩ := sx_project ho ax h oe pt et cover x
    exact sx_address r k
  have small : Thin (Links A) := fun {x y} row => thin
    (fun z => (s _ _).trans ((row z).trans (s _ _).symm))
  obtain ⟨i,fi,_,p⟩ := sx_frame g (sx_vertex zero) ho small ax et rot
    (sx_detect ho ne ax pt et rot cover)
  have q := spine_under s.reverse p
  have pre := q.predecessor (bn_move_slide s.reverse ((br_slide fi).mp h)) oe ao
  exact ⟨i,q,o,a,zero,pre.1,pre.2,ae⟩

end

/-! ## SymmetryCoreShift -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a h k m x y z u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open NativeIncidencePlane (Same)
open ScriptSign
variable {M : X → X → Prop}

/-- A displacement has the same local motion everywhere. Each
    pair of successive positions is obtained from the pair at
    the origin by a parallel map. Only one witness per point. -/
def sc_shift (Q : X → X → Prop) (e o : X) :=
  ∃ M a, Generation.Parallel Q M ∧ M a o ∧ Q a e ∧ M o e ∧
    ∀ x, ∃ T y, Generation.Parallel Q T ∧ T o x ∧ T e y ∧ M x y

theorem sc_translate (p : Spine Q e f o) (a : X) :
    Generation.Parallel Q (IntrinsicSum Q a) := by
  have r := (sum_laws p).reversible
  exact ⟨r.total a,r.onto a,fun n u v =>
    ⟨fun s => r.compatible n ident s u v,r.back n u v⟩⟩

theorem sc_live (sym : ∀ x y, Q x y → Q y x) (sh : sc_shift Q e o) :
    ¬ Origin Q e := by
  obtain ⟨_,a,_,_,ae,_⟩ := sh
  exact fun z => z _ (sym _ _ ae)

theorem sc_step (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (sh : sc_shift Q e o) (rot : RawOrient (sx_edges Q e o) e)
    (ax : AxisOrbit (sx_edges Q e o) e o) : sx_step Q e o := by
  have s := sx_graph sym zero (sc_live sym sh)
  obtain ⟨M,a,m,ao,ae,oe,all⟩ := sh
  refine ⟨M,a,m,ao,oe,ae,?_⟩
  intro k h nk x y xy
  have off : sx_quiet Q k e := (sc_transfer s).mpr
    (sc_reverse ((s.origin _).mp zero) ax (sc_orient s rot)
      (fun z => nk ((s.origin _).mpr z)) ((sc_transfer s).mp h))
  have same : Same Q k o e := fun t rt =>
    ⟨fun v => (zero t v).elim,fun v => (off t rt v).elim⟩
  obtain ⟨T,u,g,ox,eu,xu⟩ := all x
  have ux := (g.compare nk ox eu).mp same
  have uy := (m.compare nk xu xy).mp ident
  exact fun t rt => (ux t rt).trans (uy t rt)

end

/-! ## SymmetryCoreBase -/
section
open NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e o x y t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}

def sc_base (Q : X → X → Prop) (e o : X) :=
  (∀ x y, Q x y → Q y x) ∧ Thin Q ∧ Origin Q o ∧ sc_shift Q e o ∧
  (∀ x, ∃ y D, sc_turn Q D ∧ D x y ∧ Aligned Q e y) ∧
  (∀ x, (∃ t, Radial Q e t ∧ Q x t) ∨ sx_quiet Q e x)

end

/-! ## ReturnProjectivityFrame -/
section
open NativeIncidencePlane (Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e o a b h m z t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {M N : X → X → Prop}
variable {s g : X}

/-- Access the reference line with one motion per point. No
    simultaneous walks, return times or commutation checks. -/
def pj_axis (Q : X → X → Prop) (e o : X) :=
  ∀ a, Radial Q e a → a=o ∨
    (∃ M N, sc_pair Q M N ∧ M e a) ∧ ∀ b, SameRow Q a b → b=a

theorem pj_axes (g : sc_base Q e o) (h : pj_axis Q e o) :
    AxisOrbit (sx_edges Q e o) e o := by
  obtain ⟨sym,_,zero,sh,_⟩ := g
  have ne := sc_live sym sh
  have s := sx_graph sym zero ne
  apply rl_axes_from _ ((s.origin o).mp zero) (fun z => ne ((s.origin e).mpr z))
  intro a ra
  rcases h a ((s.radial _ _).mpr ra) with eq|⟨⟨_,_,m,ea⟩,pin⟩
  · exact .inl eq
  exact .inr ⟨⟨_,_,sc_link sym s m,ea⟩,fun b row =>
    pin b fun t => (s a t).trans ((row t).trans (s b t).symm)⟩

end

/-! ## ReturnCoAxis -/
section
open NativeIncidencePlane (Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e o a x y z w : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign

theorem co_radial (axis : pj_axis Q e o) (ne : e≠o)
    (al : Aligned Q e x) : Radial Q e x := by
  obtain ⟨z,r,row⟩ := al
  rcases r with rfl|miss
  · exact .inl (((axis _ (.inl rfl)).resolve_left ne).2 _ row).symm
  exact .inr fun ⟨w,ew,xw⟩ => miss ⟨w,ew,(row w).mpr xw⟩

theorem co_only (axis : pj_axis Q e o) (ne : e≠o)
    (out : ¬ ∀ y, Aligned Q e y) (all : ∀ x, Aligned Q x a) : a=o := by
  rcases axis _ (co_radial axis ne (all e)) with eq|⟨⟨_,_,p,ea⟩,_⟩
  · exact eq
  exact (out fun y => total_aligned_flip ((p.1.2.2 ea y).mpr (all y))).elim

end

/-! ## ReturnCoDirection -/
section
open NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e o a b d h m x y z u t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}

/-- Intermediate geometry uses ordinary incidence bridges. -/
def co_stage (Q : X → X → Prop) (e o : X) :=
  (∀ x y, Q x y → Q y x) ∧ Origin Q o ∧ (∃ M, ex_shift Q e o M) ∧
    (∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y) ∧ pj_axis Q e o

theorem co_axes (g : co_stage Q e o) : AxisOrbit (sx_edges Q e o) e o := by
  obtain ⟨sym,zero,⟨_,step⟩,_,axis⟩ := g
  have ne := ex_live_e sym step
  have h := sx_graph sym zero ne
  apply rl_axes_from _ ((h.origin o).mp zero) (fun z => ne ((h.origin e).mpr z))
  intro a ra
  rcases axis a ((h.radial _ _).mpr ra) with eq|⟨⟨_,_,m,ea⟩,pin⟩
  · exact .inl eq
  exact .inr ⟨⟨_,_,sc_link sym h m,ea⟩,fun b row =>
    pin b fun t => (h a t).trans ((row t).trans (h b t).symm)⟩

theorem co_distinct (g : co_stage Q e o) : DistinctAxis Q e := by
  have ax := co_axes g
  obtain ⟨sym,zero,⟨_,step⟩,_,axis⟩ := g
  have ne := ex_live_e sym step
  have h := sx_graph sym zero ne
  intro x y rx row
  rcases axis x rx with eq|⟨_,pin⟩
  · subst x
    exact ax.pin (fun z => ne ((h.origin _).mpr z))
      ((h.origin y).mp (fun t u => zero t ((row t).mp u)))
  exact pin y fun t => (row t).symm

/-- Move to the reference axis to decide whether a row is empty.
    The displacement gives a contact at the reference. -/
theorem co_split (g : co_stage Q e o) (x : X) :
    Origin Q x ∨ ¬ Origin Q x := by
  obtain ⟨sym,zero,⟨_,step⟩,turn,axis⟩ := g
  obtain ⟨a,_,d,xa,b,rb,row⟩ := turn x
  have move := d.origin xa
  rcases axis b rb with eq|⟨⟨_,_,m,eb⟩,_⟩
  · subst b
    exact .inl (move.mpr (fun t h => zero t ((row t).mpr h)))
  exact .inr fun z => ex_live_e sym step
    ((sc_origin m eb).mpr (fun t h => move.mp z t ((row t).mp h)))

theorem co_resolve (g : co_stage Q e o) (y : X) :
    (∃ t, Radial Q e t ∧ Q y t) ∨ sx_quiet Q e y := by
  obtain ⟨_,d⟩ := g.2.2.1
  obtain ⟨x,xy⟩ := d.1.onto y
  rcases d.2.2 x y xy with xe|h
  · exact .inr (((ex_contact_of g.1 d (fun t _ => g.2.1 t)).2 _ _ xy).mp xe)
  exact .inl h

end

/-! ## ReturnCoTest -/
section
open NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a h k m x y z w t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {H J U : X → X → Prop} {S : X → Prop}

/-- Two ways to repeat a composite can produce a single common incidence.
The start, the outputs and the column are all unmarked. -/
def co_overlap (Q D H : X → X → Prop) :=
  ∃ x y z k, Chain (Chain D H) (Chain D H) x y ∧
    Chain (Chain D D) (Chain H H) x z ∧ Q y k ∧ Q z k

/-- A single target, a single trajectory and one isolated positive answer.
Only the generator of the chosen trajectory is tested against D. -/
def co_trials (Q : X → X → Prop) (e o : X) (D : X → X → Prop) :=
  ∀ a, Radial Q e a → a=o ∨ ∃ H J S k, sc_pair Q H J ∧ ge_walk Q e H S a ∧
    S a ∧ Q a k ∧ (∀ z, S z → Q z k → z=a) ∧ co_overlap Q D H

/-- Each point can be aligned by an incidence bridge. Only one bridge
from a perpendicular point to e is tested on products. -/
def co_turns (Q : X → X → Prop) (e o : X) :=
  (∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y) ∧
  ∃ f D, sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧ co_trials Q e o D

theorem co_trace (m : sc_pair Q H J) (w : ge_walk Q e H S a) :
    ∃ W, sc_run Q e S W ∧ W H e a := by
  obtain ⟨_,r⟩ := ge_follow m w e
  obtain ⟨W,p,q,_⟩ := rb_trace r
  exact ⟨W,p,q⟩

theorem co_axis (t : co_trials Q e o D) : pj_axis Q e o := by
  intro a ra
  rcases t a ra with eq|⟨H,J,S,k,m,w,sa,ak,pin,_⟩
  · exact .inl eq
  obtain ⟨W,r,ea⟩ := co_trace m w
  exact .inr ⟨⟨_,_,sc_pair_run r m,ea⟩,
    fun z row => pin z (rb_layer_row (sc_layer r) row sa) ((row k).mp ak)⟩

theorem co_ref (t : co_trials Q e o D) (ne : e≠o) :
    ∃ S k, sx_layer Q e S ∧ S e ∧ Q e k ∧ ∀ z, S z → Q z k → z=e := by
  obtain ⟨_,_,S,k,m,w,se,ek,pin,_⟩ := (t e (.inl rfl)).resolve_left ne
  obtain ⟨_,r,_⟩ := co_trace m w
  exact ⟨S,k,sc_layer r,se,ek,pin⟩

theorem co_outside (sy : ∀ x y, Q x y → Q y x) (t : co_trials Q e o D)
    (ne : e≠o) : ¬ ∀ y, Aligned Q e y := by
  intro all
  obtain ⟨S,k,r,se,ek,_⟩ := co_ref t ne
  apply r (fun U => ∀ z, U z → Origin Q z) _ _ e se k ek
  · intro z ez y zy
    exact ge_off sy (fun h => h y zy) ez all
  rintro U ih z ⟨y,ny,uy,_⟩
  exact (ny (ih y uy)).elim

end

/-! ## ReturnCoProduct -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e a b c d h i j k l m x y z w u v : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {H J : X → X → Prop} {S : X → Prop}

/-- Cancel the outer actions of the two repeated products by taking
a preimage of the comparison column. This works with many names per row. -/
theorem co_cancel (d : Bridge Q Q D) (m : sc_pair Q H J) (h : co_overlap Q D H) :
    rs_edge Q H J D := by
  obtain ⟨x,y,z,k,⟨c,⟨b,xb,bc⟩,r,cr,ry⟩,⟨a,⟨u,xu,ua⟩,v,av,vz⟩,yk,zk⟩ := h
  obtain ⟨j,jk⟩ := m.2.1.2.1 k
  obtain ⟨i,ij⟩ := m.2.1.2.1 j
  obtain ⟨l,li⟩ := d.right i
  have ul := (d.edge ua li).mpr ((m.2.2 av ij).mpr ((m.2.2 vz jk).mpr zk))
  exact ⟨b,l,r,j,(d.same_row xu xb l).mp ul,⟨c,bc,cr⟩,⟨i,li,ij⟩,(m.2.2 ry jk).mpr yk⟩

/-- Conversely a single crossed edge always gives a common incidence
of the two composites. No unit, axis, symmetry or displacement is used. -/
theorem co_expand (d : Bridge Q Q D) (m : sc_pair Q H J) (h : rs_edge Q H J D) :
    co_overlap Q D H := by
  obtain ⟨b,l,r,j,bl,⟨c,bc,cr⟩,⟨i,li,ij⟩,rj⟩ := h
  obtain ⟨x,xb⟩ := d.right b
  obtain ⟨a,ba⟩ := d.left b
  obtain ⟨v,av⟩ := m.1.1 a
  obtain ⟨z,vz⟩ := m.1.1 v
  obtain ⟨y,ry⟩ := m.1.1 r
  obtain ⟨k,jk⟩ := m.2.1.1 j
  exact ⟨x,y,z,k,⟨c,⟨b,xb,bc⟩,r,cr,ry⟩,⟨a,⟨b,xb,ba⟩,v,av,vz⟩,
    (m.2.2 ry jk).mp rj,(m.2.2 vz jk).mp ((m.2.2 av ij).mp ((d.edge ba li).mp bl))⟩

theorem co_of_natural (d : Bridge Q Q D) (m : sc_pair Q H J)
    (r : rs_natural Q D H) (ek : Q e k) : co_overlap Q D H := by
  obtain ⟨x,ex⟩ := d.left e
  obtain ⟨y,ey⟩ := m.1.1 e
  obtain ⟨z,yz⟩ := d.left y
  obtain ⟨w,xw⟩ := m.1.1 x
  obtain ⟨i,ki⟩ := d.left k
  obtain ⟨j,ij⟩ := m.2.1.1 i
  exact co_expand d m ⟨e,k,z,j,ek,⟨y,ey,yz⟩,⟨i,ki,ij⟩,
    (r ex ey yz xw j).mpr ((m.2.2 xw ij).mp ((d.edge ex ki).mp ek))⟩

theorem co_iterate {W : (X → X → Prop) → X → X → Prop}
    (d : Bridge Q Q D) (m : sc_pair Q H J) (r : rs_natural Q D H)
    (run : sc_run Q e S W) : rs_natural Q D (W H) :=
  run (fun _ L => rs_natural Q D (L H)) r fun _ _ ih => rs_compose d m ih r

end

/-! ## ReturnCoRigid -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o a b c d h j k l m x y z w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M N : X → X → Prop}
variable {P T U V : X → X → Prop}

theorem co_faithful (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (ne : ¬ Origin Q e) (axis : pj_axis Q e o) (out : ¬ ∀ y, Aligned Q e y)
    (rot : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (m : sc_pair Q M N) (p : sc_pair Q P T) (nx : ¬ Origin Q x)
    (xa : M x a) (xb : P x b) (row : SameRow Q a b)
    (yu : M y u) (yv : P y v) : SameRow Q u v := by
  obtain ⟨w,D,d,xw,al⟩ := rot x
  have neq : e≠o := fun eq => ne (eq.symm ▸ zero)
  obtain ⟨⟨U,V,h,ew⟩,_⟩ := (axis _ (co_radial axis neq al)).resolve_left
    (fun eq => nx ((d.origin xw).mpr (eq.symm ▸ zero)))
  obtain ⟨a',aa⟩ := d.left a
  obtain ⟨b',bb⟩ := d.left b
  obtain ⟨y',yy⟩ := d.left y
  obtain ⟨u',uu⟩ := d.left u
  obtain ⟨v',vv⟩ := d.left v
  obtain ⟨k,ky⟩ := h.1.2.1 y'
  exact (ir_push_row d uu vv).mpr (ge_determined sym (fun _ r => (axis _ r).imp id And.left)
    (fun _ => co_radial axis neq) out
    (sc_join h (ir_pair d m)) (sc_join h (ir_pair d p))
    ⟨w,ew,x,a,xw,aa,xa⟩ ⟨w,ew,x,b,xw,bb,xb⟩ ((ir_push_row d aa bb).mp row)
    (x:=k) ⟨y',ky,y,u,yy,uu,yu⟩ ⟨y',ky,y,v,yy,vv,yv⟩)

theorem co_natural (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (ne : ¬ Origin Q e) (axis : pj_axis Q e o) (out : ¬ ∀ y, Aligned Q e y)
    (rot : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (d : Bridge Q Q D) (m : sc_pair Q M N) (test : co_overlap Q D M) :
    rs_natural Q D M := by
  obtain ⟨j,u,v,w,ju,⟨y,jy,yv⟩,⟨l,ul,lw⟩,vw⟩ := co_cancel d m test
  obtain ⟨z,zw⟩ := d.right w
  have p := ir_pair d.flip m
  obtain ⟨k,jk⟩ := p.1.1 j
  have uz : ir_push (Reverse D) N u z := ⟨l,w,ul,zw,lw⟩
  have eq := ge_touch (ge_same_direction m p jy jk)
    ((d.edge yv zw).mpr vw) ((p.2.2 jk uz).mp ju)
  intro x a b c t xb xa at' bc
  obtain ⟨h,hc⟩ := d.right c
  exact (ir_push_row d at' hc).mp (co_faithful sym zero ne axis out rot m p
    (fun silent => silent _ ju) jy jk eq xa ⟨b,c,xb,hc,bc⟩)

end

/-! ## ReturnEntryOverlap -/
section
variable {X : Type} {Q : X → X → Prop}
variable {a b d i j l x y w u v : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {H J V : X → X → Prop}

/-- One positive reading survives the movement of both labels by D. -/
def ent_survives (Q D H : X → X → Prop) :=
  ∃ x y u v, D x u ∧ D y v ∧ Chain H Q x y ∧ Chain H Q u v

theorem ent_aligned (d : Bridge Q Q D) (p : sc_pair Q H J)
    (xu : D x u) (xa : H x a) (ar : D a i) (ub : H u b) : Aligned Q i b :=
  (p.1.2.2 ub i).mp (total_aligned_flip ((ir_aligned d xu ar).mp (p.1.aligned xa)))

theorem ent_overlap (d : Bridge Q Q D) (p : sc_pair Q H J) :
    ent_survives Q D H ↔ co_overlap Q D H := by
  constructor
  · rintro ⟨x,y,u,v,xu,yv,⟨a,xa,ay⟩,b,ub,bv⟩
    obtain ⟨i,ai⟩ := d.left a
    obtain ⟨l,ly⟩ := p.2.1.2.1 y
    obtain ⟨w,lw⟩ := d.left l
    obtain ⟨j,wj⟩ := p.2.1.1 w
    have row := ge_touch (ent_aligned d p xu xa ai ub) ((d.edge ai yv).mp ay) bv
    have xl := (p.2.2 xa ly).mpr ay
    exact co_expand d p ⟨x,l,i,j,xl,⟨a,xa,ai⟩,⟨w,lw,wj⟩,
      (row j).mpr ((p.2.2 ub wj).mp ((d.edge xu lw).mp xl))⟩
  intro s
  obtain ⟨x,l,i,j,xl,⟨a,xa,ai⟩,⟨w,lw,wj⟩,ij⟩ := co_cancel d p s
  obtain ⟨y,ly⟩ := p.2.1.1 l
  obtain ⟨u,xu⟩ := d.left x
  obtain ⟨v,yv⟩ := d.left y
  obtain ⟨b,ub⟩ := p.1.1 u
  have ay := (p.2.2 xa ly).mp xl
  have row := ge_touch (ent_aligned d p xu xa ai ub) ij ((p.2.2 ub wj).mp ((d.edge xu lw).mp xl))
  exact ⟨x,y,u,v,xu,yv,⟨a,xa,ay⟩,b,ub,(row v).mp ((d.edge ai yv).mp ay)⟩

theorem ent_row (p : sc_pair Q H J) (xa : H x a) :
    Chain H Q x y ↔ Q a y :=
  ⟨fun ⟨_,xz,zy⟩ => (sc_row p xz xa y).mp zy,fun ay => ⟨a,xa,ay⟩⟩

theorem ent_exact (d : sc_pair Q D V) (p : sc_pair Q H J)
    (xa : H x a) (ai : D a i) (ub : H u b) :
    (∀ y v, V y v → (Chain H Q x y ↔ Chain H Q u v)) ↔ SameRow Q i b := by
  constructor
  · intro s v
    obtain ⟨y,yv⟩ := d.2.1.2.1 v
    exact (d.2.2 ai yv).symm.trans ((ent_row p xa).symm.trans ((s y v yv).trans (ent_row p ub)))
  intro row y v yv
  exact (ent_row p xa).trans ((d.2.2 ai yv).trans ((row v).trans (ent_row p ub).symm))

end

/-! ## ReturnExposureSeparationAxis -/
section
open NativeIncidencePlane (Origin Radial)
open PencilMoves (zero_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b h k m x z w v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open NativeIncidencePlane (Same)
open ScriptSign
variable {s g : X}

/-- The axial projection follows from the contact decision and axial symmetry. -/
theorem ev_project (g : sc_base Q e o) (ax : pj_axis Q e o) (x : X) :
    ∃ a, Radial Q e a ∧ Same Q e x a := by
  have axes := pj_axes g ax
  obtain ⟨sym,_,zero,sh,turn,test⟩ := g
  have ne := sc_live sym sh
  have s := sx_graph sym zero ne
  have m := sc_step sym zero sh (sc_position s turn) axes
  have nz := (s.origin _).mp zero
  obtain ⟨t,rt,et⟩ := (test e).resolve_right
    (fun z => (sx_reverse sym zero m z ne).2 ⟨e,.inl rfl,fun _ => Iff.rfl⟩)
  rcases test x with ⟨v,rv,xv⟩|silent
  · have pt := sc_at nz axes (fun h => ne ((s.origin _).mpr h))
      ((aligned_change s e e).mp ⟨e,.inl rfl,fun _ => Iff.rfl⟩)
    have reach {k w : X} (rk : Radial Q e k) (wk : Q w k) : Partner (sx_edges Q e o) e k :=
      sc_at nz axes (fun h => (s.origin _).mpr h _ (sym _ _ wk))
        ((aligned_change s e k).mp ⟨k,rk,fun _ => Iff.rfl⟩)
    obtain ⟨U,V,h,tv⟩ := pair_then (pair_back (reach rt et)) (reach rv xv)
    obtain ⟨a,ea⟩ := h.2.1.1 e
    have av := links_swap ((h.link tv ea).mp (links_swap ((s _ _).mp et)))
    have same := sx_same_contact nz axes ((s.radial _ _).mp rv) ((s _ _).mp xv) av
    exact ⟨a,(s.radial _ _).mpr (axes.2 e a pt ⟨_,_,h.swap,ea⟩),
      fun w rw => (s _ _).trans ((same w ((s.radial _ _).mp rw)).trans (s _ _).symm)⟩
  exact ⟨o,zero_axis zero,fun w rw =>
    ⟨fun h => (silent _ rw h).elim,fun h => (zero _ h).elim⟩⟩

/-- Pull a point back by a translation to its axial projection.
    The residual has no contact on the reference direction. -/
theorem ev_residual (g : sc_base Q e o) (ax : pj_axis Q e o) (x : X) :
    ∃ a b P, Radial Q e a ∧ sx_quiet Q e b ∧ Generation.Parallel Q P ∧ P o a ∧ P b x := by
  obtain ⟨a,ra,xa⟩ := ev_project g ax x
  obtain ⟨sym,_,zero,sh,_⟩ := g
  have ne := sc_live sym sh
  obtain ⟨_,_,_,_,_,_,move⟩ := sh
  obtain ⟨P,_,p,oa,_⟩ := move a
  obtain ⟨b,bx⟩ := p.onto x
  have bo := (p.compare ne bx oa).mpr xa
  exact ⟨a,b,P,ra,fun t rt hit => zero t ((bo t rt).mp hit),p,oa,bx⟩

theorem ev_off (g : sc_base Q e o) (ax : pj_axis Q e o) (nx : ¬ Aligned Q e x) :
    ∃ f, ¬ Origin Q f ∧ sx_quiet Q e f := by
  obtain ⟨a,b,P,ra,q,p,oa,bx⟩ := ev_residual g ax x
  refine ⟨b,?_,q⟩
  intro z
  exact nx ⟨a,ra,dc_parallel_row g.1 p oa bx
    (fun t => ⟨fun h => (g.2.2.1 _ h).elim,fun h => (z _ h).elim⟩)⟩

end

/-! ## ReturnExposureSeparationQuiet -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e o a d h k l m x y z w v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open NativeIncidencePlane (Same)
open ScriptSign
variable {D : X → X → Prop}
variable {s g : X}

/-- Agreement on normal probes only depends on the axial direction. -/
theorem ev_axis_quiet (ax : AxisOrbit K e o) (ho : Origin (Links K) o)
    (r : Aligned (Links K) e x) (nx : ¬ Origin (Links K) x) (k : X) :
    sx_quiet (Links K) x k ↔ sx_quiet (Links K) e k := by
  have p := sc_at ho ax nx r
  have test (a : X) : sx_quiet (Links K) a k ↔ Same (Links K) a k o :=
    ⟨fun z w rw => ⟨fun h => (z _ rw h).elim,fun h => (ho _ h).elim⟩,
     fun s w rw h => ho _ ((s w rw).mp h)⟩
  exact (test x).trans ((cm_partner_same p _ _).trans (test e).symm)

theorem ev_axial (g : sc_base Q e o) (ax : pj_axis Q e o) (r : Aligned Q e x) :
    ev_step Q x e e := by
  have axes := pj_axes g ax
  obtain ⟨sym,_,zero,sh,turn,_⟩ := g
  have ne := sc_live sym sh
  have s := sx_graph sym zero ne
  have nz := (s.origin _).mp zero
  have live := fun t => ne ((s.origin _).mpr t)
  have rev := sc_orient s (sc_position s turn)
  have xr := (aligned_change s _ _).mp r
  intro k q w rw
  have nk : ¬ Origin Q k := fun h => ne (fun t v => q t (.inr (fun ⟨l,z,_⟩ => h l z)) v)
  refine ⟨fun h => ?_,fun h => (q w rw h).elim⟩
  have nx : ¬ Origin Q x := fun z => z w h
  have quiet := sc_reverse nz axes rev live ((sc_transfer s).mp q)
  have next := (ev_axis_quiet axes nz xr (fun z => nx ((s.origin _).mpr z)) k).mpr quiet
  exact ((sc_transfer s).mpr
    (sc_reverse nz axes rev (fun z => nk ((s.origin _).mpr z)) next) w rw h).elim

theorem ev_bridge (sym : ∀ x y, Q x y → Q y x) (d : sc_turn Q D) : Bridge Q Q D :=
  ⟨d.1,d.2.1,fun h k => rb_turn_edge sym d h k⟩

/-- Self-silence is equivalent to the zero row, before choosing any
    complementary direction. -/
theorem ev_anisotropy (g : sc_base Q e o) (ax : pj_axis Q e o) (x : X) :
    sx_quiet Q x x ↔ Origin Q x := by
  have axes := pj_axes g ax
  obtain ⟨sym,_,zero,sh,turn,_⟩ := g
  have s := sx_graph sym zero (sc_live sym sh)
  have m := sc_step sym zero sh (sc_position s turn) axes
  refine ⟨?_,fun z t _ => z t⟩
  intro quiet t hit
  obtain ⟨a,_,d,xa,ea⟩ := turn x
  have br := ev_bridge sym d
  have na : ¬ Origin Q a := fun h => (br.origin xa).mpr h t hit
  have q := (sc_transfer s).mp (sn_move_quiet br xa xa quiet)
  have q' := (ev_axis_quiet axes ((s.origin _).mp zero) ((aligned_change s _ _).mp ea)
    (fun h => na ((s.origin _).mpr h)) a).mp q
  exact (sx_reverse sym zero m ((sc_transfer s).mpr q') na).2 ea

end

/-! ## ReturnCoRank -/
section
open NativeIncidencePlane (Origin Radial)
open PencilMoves (zero_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b d k m x y z w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open NativeIncidencePlane (Same)
open ScriptSign
variable {D : X → X → Prop}
variable {M N : X → X → Prop}
variable {A : X → X → Prop} {S : X → Prop}

theorem co_reverse (g : co_stage Q e o) (ny : ¬ Origin Q y)
    (xy : sx_quiet Q x y) : sx_quiet Q y x := by
  obtain ⟨_,step⟩ := g.2.2.1
  have s := sx_graph g.1 g.2.1 (ex_live_e g.1 step)
  exact (sc_transfer s).mpr (sc_reverse ((s.origin _).mp g.2.1) (co_axes g)
    (gr_orient s g.2.2.2.1) (fun z => ny ((s.origin _).mpr z))
    ((sc_transfer s).mp xy))

theorem co_line_test (g : co_stage Q e o) (nx : ¬ Origin Q x) (k : X) :
    (∃ t, Radial Q x t ∧ Q k t) ∨ sx_quiet Q x k := by
  obtain ⟨_,step⟩ := g.2.2.1
  have ne := ex_live_e g.1 step
  have s := sx_graph g.1 g.2.1 ne
  have zero := (s.origin _).mp g.2.1
  have test (z : X) :
      (∃ t, Radial (Links (sx_edges Q e o)) e t ∧ Links (sx_edges Q e o) z t) ∨
      sx_quiet (Links (sx_edges Q e o)) e z :=
    (co_resolve g z).imp (fun ⟨t,rt,zt⟩ => ⟨t,(s.radial _ _).mp rt,(s _ _).mp zt⟩)
      (sc_transfer s).mp
  have rot := gr_orient s g.2.2.2.1
  rcases tr_test zero (fun z => ne ((s.origin _).mpr z)) (co_axes g) rot test
      (fun z => nx ((s.origin _).mpr z)) k with ⟨t,r,u⟩|q
  · exact .inl ⟨_,(s.radial _ _).mpr r,(s _ _).mpr u⟩
  exact .inr ((sc_transfer s).mpr q)

theorem co_along (g : co_stage Q e o) (nx : ¬ Origin Q x)
    (nt : ¬ Origin Q t) (xt : Radial Q x t) (q : sx_quiet Q f x) : sx_quiet Q f t := by
  obtain ⟨_,step⟩ := g.2.2.1
  have s := sx_graph g.1 g.2.1 (ex_live_e g.1 step)
  have rot := gr_orient s g.2.2.2.1
  obtain ⟨M,N,m,tx⟩ := sc_orbit ((s.origin _).mp g.2.1) (co_axes g) rot
    (fun z => nt ((s.origin _).mpr z)) (fun z => nx ((s.origin _).mpr z))
    (total_aligned_flip ⟨_,(s.radial _ _).mp xt,fun _ => Iff.rfl⟩)
  have p := sc_pair_of s m
  intro u ru tu
  obtain ⟨v,uv⟩ := p.2.1.1 u
  obtain ⟨w,rw,row⟩ := (p.2.1.2.2 uv f).mp ⟨_,ru,fun _ => Iff.rfl⟩
  exact q w rw (g.1 _ _ ((row x).mpr (g.1 _ _ ((p.2.2 tx uv).mp tu))))

theorem co_one_line (g : co_stage Q e o) (ek : Q e k)
    (nf : ¬ Origin Q f) (fe : sx_quiet Q f e)
    (pin : ∀ z, sx_quiet Q f z → Q z k → z=e) :
    ∀ z, sx_quiet Q f z → Aligned Q e z := by
  intro x fx
  rcases co_split g x with ox|nx
  · exact ⟨x,zero_axis ox,fun _ => Iff.rfl⟩
  rcases co_line_test g nx k with ⟨t,xt,kt⟩|q
  · have nt : ¬ Origin Q t := fun z => z k (g.1 _ _ kt)
    have te := pin t (co_along g nx nt xt fx) (g.1 _ _ kt)
    exact total_aligned_flip ⟨t,xt,fun _ => te ▸ Iff.rfl⟩
  have nk : ¬ Origin Q k := fun z => z _ (g.1 _ _ ek)
  obtain ⟨M,step⟩ := g.2.2.1
  obtain ⟨y,xy⟩ := step.1.total x
  have se {b} (nb : ¬ Origin Q b) (bx : sx_quiet Q b x) : Same Q b y e :=
    (step.1.compare nb xy step.2.1).mp
      (fun t rt => ⟨fun u => (bx t rt u).elim,fun u => (g.2.1 t u).elim⟩)
  have fy : sx_quiet Q f y := fun t rt u => fe _ rt ((se nf fx t rt).mp u)
  have yk := (se nk (co_reverse g nk q) k (.inl rfl)).mpr ek
  obtain rfl := pin y fy yk
  apply False.elim
  apply nx
  intro t xt
  have nt : ¬ Origin Q t := fun z => z _ (g.1 _ _ xt)
  have xo := (step.1.compare nt xy step.2.1).mpr (fun _ _ => Iff.rfl)
  exact g.2.1 _ ((xo t (.inl rfl)).mp xt)

theorem co_on_line (g : co_stage Q e o) (x y : X)
    (ex : Aligned Q e x) (ey : Aligned Q e y) : Aligned Q x y := by
  rcases co_split g x with ox|nx
  · exact total_aligned_flip ⟨x,zero_axis ox,fun _ => Iff.rfl⟩
  obtain ⟨t,rt,row⟩ := ex
  have eq : x=t := co_distinct g rt (fun z => (row z).symm)
  subst t
  obtain ⟨⟨_,_,m,ex⟩,_⟩ := (g.2.2.2.2 x rt).resolve_left (fun eq => nx (eq.symm ▸ g.2.1))
  exact total_aligned_flip ((m.1.2.2 ex y).mp (total_aligned_flip ey))

/-- Put any live middle label on the reference line. -/
theorem co_turn_quiet (g : co_stage Q e o) (nf : ¬ Origin Q f) :
    ∃ D, Bridge Q Q D ∧ ∀ x u, D x u → (sx_quiet Q f x ↔ sx_quiet Q e u) := by
  obtain ⟨a,D,d,fa,ea⟩ := g.2.2.2.1 f
  have br := d
  have na : ¬ Origin Q a := fun z => nf ((br.origin fa).mpr z)
  obtain ⟨_,step⟩ := g.2.2.1
  have s := sx_graph g.1 g.2.1 (ex_live_e g.1 step)
  refine ⟨D,br,fun x u xu => ?_⟩
  have q : sx_quiet Q f x ↔ sx_quiet Q a u :=
    ⟨sn_move_quiet br fa xu,sn_move_quiet br.flip fa xu⟩
  exact q.trans ((sc_transfer s).trans ((ev_axis_quiet (co_axes g) ((s.origin _).mp g.2.1)
    ((aligned_change s _ _).mp ea) (fun t => na ((s.origin _).mpr t)) u).trans
      (sc_transfer s).symm))

/-- Once a single live middle has only one perpendicular
    direction, transitivity propagates it to every live middle. -/
theorem co_propagate (g : co_stage Q e o) (nf : ¬ Origin Q f)
    (only : ∀ z, sx_quiet Q f z → Aligned Q e z) :
    ∀ z, sx_next Q (sx_quiet Q e) z → Aligned Q e z := by
  obtain ⟨D,d,fd⟩ := co_turn_quiet g nf
  rintro z ⟨y,ny,ey,yz⟩
  obtain ⟨A,r,ay⟩ := co_turn_quiet g ny
  obtain ⟨a,ea⟩ := r.left e
  obtain ⟨b,zb⟩ := r.left z
  obtain ⟨x,xa⟩ := d.right a
  obtain ⟨w,wb⟩ := d.right b
  have fx := (fd _ _ xa).mpr ((ay _ _ ea).mp (co_reverse g ny ey))
  have fw := (fd _ _ wb).mpr ((ay _ _ zb).mp yz)
  exact four_aligned r.flip ea zb (four_aligned d xa wb
    (co_on_line g _ _ (only x fx) (only w fw)))

theorem co_one_time (g : co_stage Q e o) {S : X → Prop}
    (r : sx_layer Q e S) (se : S e) (ek : Q e k)
    (pin : ∀ z, S z → Q z k → z=e) :
    ∀ z, sx_next Q (sx_quiet Q e) z → Aligned Q e z := by
  obtain ⟨_,step⟩ := g.2.2.1
  obtain ⟨f,nf,fe,incl⟩ := er_last r (ex_live_e g.1 step) se
  exact co_propagate g nf (co_one_line g ek nf fe (fun z q => pin z (incl z q)))

end

/-! ## ReturnFrameSeed -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e f o d x y z t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}

/-- The weak stage before choosing a sign. This intermediate has no
product constraint, growing displacement or specified polarity. -/
def cf_seed (Q : X → X → Prop) (e o : X) (M : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ ex_shift Q e o M ∧ ct_axis Q e o ∧
  (∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y) ∧
  ∃ f, ¬ Origin Q f ∧ sx_quiet Q e f

theorem cf_seed_of (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (zero : Origin Q o) (turns : co_turns Q e o) : cf_seed Q e o M := by
  obtain ⟨turn,f,D,q,d,fe,t⟩ := turns
  have live := ex_live_e sym step
  have nf : ¬ Origin Q f := fun z => live ((d.origin fe).mp z)
  have axis := co_axis t
  have st : co_stage Q e o := ⟨sym,zero,⟨M,step⟩,turn,axis⟩
  obtain ⟨_,_,r,se,ek,pin⟩ := co_ref t (fun eq => live (eq.symm ▸ zero))
  exact ⟨sym,step,⟨⟨_,sc_layer (sc_twice Q e),⟨f,nf,q,co_reverse st nf q⟩,
    co_one_time st r se ek pin⟩,axis⟩,turn,f,nf,q⟩

theorem cf_classify (g : cf_seed Q e o M) (x : X) :
    (Origin Q x ↔ x=o) ∧ (x=o ∨ ∃ t, Q x t) :=
  ex_classify g.1 g.2.1 g.2.2.1.1 (fun _ r => ct_partner g.2.2.1 r) g.2.2.2.1 x

theorem cf_empty (g : cf_seed Q e o M) :
    Origin Q o ∧ (∀ x, Origin Q x ↔ x=o) :=
  ⟨(cf_classify g o).1.mpr rfl,fun x => (cf_classify g x).1⟩

end

/-! ## ReturnFrameSpace -/
section
open NativeIncidencePlane (Origin Radial)
open PencilMoves (zero_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h j k l m x y z u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open NativeIncidencePlane (Same)
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {A P T U V : X → X → Prop}

/-- Every point can be reached by a motion of the same projection
    geometry. No requirement of progress is used. -/
theorem cf_move (g : cf_seed Q e o M) (x : X) : ∃ T, Generation.Parallel Q T ∧ T o x := by
  have z := (cf_empty g).1
  have l := ex_live_e g.1 g.2.1
  have s := sx_graph g.1 z l
  obtain ⟨_,p,u⟩ := rl_translate ((s.origin o).mp z) (fun h => l ((s.origin e).mpr h))
    (gr_axes g.1 z l (g.2.2.1)) (gr_orient s g.2.2.2.1)
    (parallel_under s g.2.1.1) g.2.1.2.1 x
  exact ⟨_,parallel_under s.reverse p,u⟩

theorem cf_pair (g : cf_seed Q e o M) (d : sc_pair Q U V) :
    Generation.Parallel Q U ∧ U o o := by
  obtain ⟨z,c⟩ := cf_empty g
  have s := sx_graph g.1 z (ex_live_e g.1 g.2.1)
  obtain ⟨a,oa⟩ := d.1.1 o
  exact ⟨parallel_under s.reverse (sc_link g.1 s d).parallel,
    (c a).mp ((sc_origin d oa).mp z) ▸ oa⟩

theorem cf_live (g : cf_seed Q e o M) (p : Generation.Parallel Q P)
    (oo : P o o) (xy : P x y) : Origin Q x ↔ Origin Q y := by
  obtain ⟨z,c⟩ := cf_empty g
  constructor
  · intro zx
    have row := dc_parallel_row g.1 p oo xy (fun t => ⟨fun h => (z t h).elim,fun h => (zx t h).elim⟩)
    exact fun t h => z t ((row t).mpr h)
  intro zy
  have row := dc_parallel_row g.1 (parallel_reverse p) oo xy
    (fun t => ⟨fun h => (z t h).elim,fun h => (zy t h).elim⟩)
  exact fun t h => z t ((row t).mpr h)

/-- Every parallel motion fixing zero preserves each direction. -/
theorem cf_aligned (g : cf_seed Q e o M) (p : Generation.Parallel Q P)
    (oo : P o o) (xy : P x y) : Aligned Q x y := by
  obtain ⟨z,c⟩ := cf_empty g
  have r := g.2.2.1
  have l := ex_live_e g.1 g.2.1
  have s := sx_graph g.1 z l
  have ax := gr_axes g.1 z l r
  have rot := gr_orient s g.2.2.2.1
  have ho := (s.origin o).mp z
  have ne := fun h => l ((s.origin e).mpr h)
  obtain ⟨f,nf,ef⟩ := g.2.2.2.2
  obtain ⟨k,nk,kx⟩ := tr_perp ho ne ax rot (fun h => nf ((s.origin f).mpr h))
    ((sc_transfer s).mp ef) x
  have self : ¬ sx_quiet Q e e := fun q => z e (((ex_contact g.1 g.2.1 r.1).2 _ _ g.2.1.2.1).mpr q)
  have quiet : Same (Links (sx_edges Q e o)) k o x :=
    fun t rt => ⟨fun h => (ho t h).elim,fun h => (kx t rt h).elim⟩
  have ky := ((parallel_under s p).compare nk oo xy).mp quiet
  rcases (ex_classify g.1 g.2.1 r.1 (fun _ h => ct_partner r h) g.2.2.2.1 x).2 with eq|⟨t,xt⟩
  · have zy := (cf_live g p oo xy).mp ((c x).mpr eq)
    exact ⟨y,zero_axis zy,fun _ => Iff.rfl⟩
  have nx := fun h => (s.origin x).mpr h t xt
  exact (aligned_change s _ _).mpr (tr_local ho ne ax rot (tr_layers s r.1)
    (fun q => self ((sc_transfer s).mpr q)) nx nk (sc_reverse ho ax rot nx kx)
    (fun t rt h => ho t ((ky t rt).mpr h)))

theorem cf_slide_unit (g : cf_seed Q e o M) (nf : ¬ Origin Q f) (ef : sx_quiet Q e f) :
    ∃ U V, sc_pair Q U V ∧ U o o ∧ Chain U M o e ∧ Slide Q f (Chain U M) := by
  obtain ⟨zero,_⟩ := cf_empty g
  have ne := ex_live_e g.1 g.2.1
  have s := sx_graph g.1 zero ne
  have loc := g.2.2.1
  have ax := gr_axes g.1 zero ne loc
  have rot := gr_orient s g.2.2.2.1
  have z := (s.origin o).mp zero
  have live := fun h => ne ((s.origin e).mpr h)
  have n := fun h => nf ((s.origin f).mpr h)
  have q := (sc_transfer s).mp ef
  have self : ¬ sx_quiet Q e e :=
    fun v => zero e (((ex_contact g.1 g.2.1 loc.1).2 _ _ g.2.1.2.1).mpr v)
  have test (k : X) : (∃ t, Radial (Links (sx_edges Q e o)) e t ∧
      Links (sx_edges Q e o) k t) ∨ sx_quiet (Links (sx_edges Q e o)) e k :=
    (ex_decide g.1 g.2.1 loc.1 k).imp (fun ⟨t,r,h⟩ =>
      ⟨t,(s.radial _ _).mp r,(s _ _).mp h⟩) (sc_transfer s).mp
  obtain ⟨a,ae⟩ := (ex_contact g.1 g.2.1 loc.1).1
  obtain ⟨x,xf⟩ := tr_filled z ax rot ((s _ _).mp (g.1 _ _ ae)) n
  have p := parallel_under s g.2.1.1
  obtain ⟨U,V,y,d,oo,xy,yf⟩ := uf_compensate z live ax rot test p g.2.1.2.1 n q xf
  have oe : Chain U M o e := ⟨o,oo,g.2.1.2.1⟩
  have slide := tr_slide z live ax rot (tr_layers s loc.1) (fun v => self ((sc_transfer s).mpr v))
    (chain_parallel d.parallel p) oe test q xy xf yf
  exact ⟨U,V,sc_pair_of s d,oo,oe,bn_move_slide s.reverse slide⟩

theorem cf_reverse (g : cf_seed Q e o M) (ny : ¬ Origin Q y)
    (q : sx_quiet Q x y) : sx_quiet Q y x := by
  have z := (cf_empty g).1
  have l := ex_live_e g.1 g.2.1
  have s := sx_graph g.1 z l
  exact (sc_transfer s).mpr (sc_reverse ((s.origin o).mp z) (gr_axes g.1 z l (g.2.2.1))
    (gr_orient s g.2.2.2.1) (fun h => ny ((s.origin y).mpr h)) ((sc_transfer s).mp q))

/-- Transport the compensated motion to any point on the reference axis.
    No length comparison at the new point is required. -/
theorem cf_axis_slide (g : cf_seed Q e o M) (nk : ¬ Origin Q k)
    (al : Aligned Q e a) (ka : Same Q k o a) : ∃ T, Slide Q k T ∧ T o a := by
  obtain ⟨z,c⟩ := cf_empty g
  have l := ex_live_e g.1 g.2.1
  have ne : e≠o := fun eq => l ((c _).mpr eq)
  rcases ct_partner (g.2.2.1) (ct_aligned ne g.2.2.1 al) with eq|⟨U,V,d,ea⟩
  · subst a
    refine ⟨Eq,⟨⟨fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩,?_⟩,?_⟩,rfl⟩
    · rintro _ _ _ _ _ _ rfl rfl
      exact Iff.rfl
    rintro _ _ rfl
    exact ident
  have na := fun h => l ((sc_origin d ea).mpr h)
  have ak := cf_reverse g na (x:=k) (fun t rt h => z t ((ka t rt).mpr h))
  have ek : sx_quiet Q e k := by
    intro t rt kt
    obtain ⟨v,rv,row⟩ := total_aligned_flip ((d.1.2.2 ea t).mp
      (total_aligned_flip (show Aligned Q e t from ⟨t,rt,fun _ => Iff.rfl⟩)))
    exact ak v rv (g.1 _ _ ((row k).mpr (g.1 _ _ kt)))
  obtain ⟨_,_,_,_,oe,sl⟩ := cf_slide_unit g nk ek
  obtain ⟨p,oo⟩ := cf_pair g d
  exact ⟨_,via_motion (parallel_reverse p) nk sl,o,e,oo,oe,ea⟩

theorem cf_begin (g : cf_seed Q e o M) (nk : ¬ Origin Q k)
    (ka : Same Q k o a) : ∃ T, Slide Q k T ∧ T o a := by
  obtain ⟨b,D,d,ab,al⟩ := g.2.2.2.1 a
  obtain ⟨j,kj⟩ := d.left k
  obtain ⟨t,ot⟩ := d.left o
  obtain ⟨z,c⟩ := cf_empty g
  have oo : D o o := (c t).mp ((d.origin ot).mp z) ▸ ot
  obtain ⟨T,s,ob⟩ := cf_axis_slide g (fun h => nk ((d.origin kj).mpr h)) al (d.same kj oo ab ka)
  exact ⟨_,via_slide d kj s,o,b,oo,ob,ab⟩

/-- All slides exist, even if the specified displacement has a fixed
    point and the entire incidence graph admits no calibrated unit. -/
theorem cf_slides (g : cf_seed Q e o M) : Generation.Slides Q := by
  intro k nk x y s
  obtain ⟨T,t,ox⟩ := cf_move g x
  obtain ⟨a,ay⟩ := t.onto y
  obtain ⟨A,sl,oa⟩ := cf_begin g nk ((t.compare nk ox ay).mpr s)
  exact ⟨_,via_motion (parallel_reverse t) nk sl,o,a,ox,oa,ay⟩

/-- A moving row must lie in every fixed direction. For this implication
    no action on the opposite endpoint of incidence is assumed. -/
theorem cf_spread (g : cf_seed Q e o M) (p : Generation.Parallel Q P)
    (oo : P o o) (xy : P x y) :
    SameRow Q x y ∨ ∀ a b, P a b → SameRow Q a b → Radial Q a x := by
  obtain ⟨u,r,s⟩ := cf_aligned g p oo xy
  rcases r with eq|miss
  · subst u
    exact .inl s
  right
  intro a b ab fixed
  right
  rintro ⟨t,at',xt⟩
  have live : ¬ Origin Q t := fun z => z x (g.1 x t xt)
  have high := (p.compare live ab xy).mp (rb_shift_meet g.1 at' xt)
  have yt := (high t (.inl rfl)).mp ((fixed t).mp at')
  exact miss ⟨t,xt,(s t).mpr yt⟩

/-- Any nonzero direction has a transverse direction. -/
theorem cf_outside (g : cf_seed Q e o M) (nx : ¬ Origin Q x) : ¬ ∀ y, Aligned Q x y := by
  have z := (cf_empty g).1
  have l := ex_live_e g.1 g.2.1
  have s := sx_graph g.1 z l
  have ax := gr_axes g.1 z l (g.2.2.1)
  have rot := gr_orient s g.2.2.2.1
  have ho := (s.origin o).mp z
  obtain ⟨f,nf,ef⟩ := g.2.2.2.2
  obtain ⟨k,nk,kx⟩ := tr_perp ho (fun h => l ((s.origin e).mpr h)) ax rot
    (fun h => nf ((s.origin f).mpr h)) ((sc_transfer s).mp ef) x
  have xk := sc_reverse ho ax rot (fun h => nx ((s.origin _).mpr h)) kx
  exact ge_off g.1 (fun h => nk ((s.origin k).mp h)) ((sc_transfer s).mpr xk)

theorem cf_swap_line (g : cf_seed Q e o M) (nx : ¬ Origin Q x) (na : ¬ Origin Q a)
    (ax : Aligned Q a x) : Aligned Q x y → Aligned Q a y := by
  have z := (cf_empty g).1
  have l := ex_live_e g.1 g.2.1
  have s := sx_graph g.1 z l
  obtain ⟨_,_,m,ea⟩ := sc_orbit ((s.origin o).mp z) (gr_axes g.1 z l (g.2.2.1))
    (gr_orient s g.2.2.2.1) (fun h => na ((s.origin _).mpr h))
    (fun h => nx ((s.origin _).mpr h)) ((aligned_change s _ _).mp ax)
  exact fun xy => (aligned_change s _ _).mpr (total_on_axis m ea ((aligned_change s _ _).mp xy))

/-- A parallel motion fixing zero and one other row fixes every row. -/
theorem cf_centred (g : cf_seed Q e o M) (p : Generation.Parallel Q P)
    (oo : P o o) (na : ¬ Origin Q a) (ab : P a b) (fixed : SameRow Q a b)
    (xy : P x y) : SameRow Q x y := by
  rcases cf_spread g p oo xy with row|off
  · exact row
  have ax : Aligned Q a x := ⟨x,off _ _ ab fixed,fun _ => Iff.rfl⟩
  have zero : Origin Q x := by
    intro t xt
    have nx : ¬ Origin Q x := fun h => h t xt
    apply cf_outside g na
    intro u
    obtain ⟨v,uv⟩ := p.total u
    rcases cf_spread g p oo uv with same|sep
    · exact cf_swap_line g nx na ax (total_aligned_flip ⟨x,off _ _ uv same,fun _ => Iff.rfl⟩)
    exact ⟨u,sep _ _ ab fixed,fun _ => Iff.rfl⟩
  have zy := (cf_live g p oo xy).mp zero
  exact fun t => ⟨fun k => (zero t k).elim,fun k => (zy t k).elim⟩

end

/-! ## ReturnFrameSum -/
section
open NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h j k l m x y z w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open NativeIncidencePlane (Same)
open ScriptSign
variable {D : X → X → Prop}
variable {M N : X → X → Prop}
variable {T U V : X → X → Prop}
variable {Y : Type} {R : Y → Y → Prop}

/-- Two live directions in the same pencil test the same projection. -/
theorem cf_four_change (g : cf_seed Q e o M) (na : ¬ Origin Q a) (nb : ¬ Origin Q b)
    (al : Aligned Q a b) (x y : X) : Same Q b x y ↔ Same Q a x y := by
  have ho := (cf_empty g).1
  have ne := ex_live_e g.1 g.2.1
  have s := sx_graph g.1 ho ne
  have ab := sc_orbit ((s.origin o).mp ho) (gr_axes g.1 ho ne (g.2.2.1))
    (gr_orient s g.2.2.2.1) (fun h => na ((s.origin a).mpr h))
    (fun h => nb ((s.origin b).mpr h)) ((aligned_change s _ _).mp al)
  exact (s.same b x y).trans ((cm_partner_same ab _ _).trans (s.same a x y).symm)

/-- If two live directions are not aligned, their joint projection
    identifies each row. This uses a move to the initial point and
    the shortening of a two-step path of quiet directions. -/
theorem cf_four_separate (g : cf_seed Q e o M) (na : ¬ Origin Q a) (nb : ¬ Origin Q b)
    (off : ¬ Aligned Q a b) : Generation.Separates Q a b := by
  have ho := (cf_empty g).1
  have ne := ex_live_e g.1 g.2.1
  have s := sx_graph g.1 ho ne
  have ax := gr_axes g.1 ho ne (g.2.2.1)
  have rot := gr_orient s g.2.2.2.1
  have z := (s.origin o).mp ho
  have self : ¬ sx_quiet Q e e :=
    fun q => ho e (((ex_contact g.1 g.2.1 (g.2.2.1).1).2 _ _ g.2.1.2.1).mpr q)
  have detect : Detects Q a b := by
    intro u low t ut
    have nu : ¬ Origin Q u := fun h => h t ut
    have au : sx_quiet Q a u := fun v r => low v (.inl r)
    have bu : sx_quiet Q b u := fun v r => low v (.inr r)
    have n : ¬ Origin (Links (sx_edges Q e o)) u := fun h => nu ((s.origin u).mpr h)
    have ub := sc_reverse z ax rot n ((sc_transfer s).mp bu)
    exact off ((aligned_change s _ _).mpr (tr_local z (fun h => ne ((s.origin e).mpr h))
      ax rot (tr_layers s (g.2.2.1).1) (fun q => self ((sc_transfer s).mpr q))
      (fun h => na ((s.origin a).mpr h)) n ((sc_transfer s).mp au) ub))
  intro u v h k
  obtain ⟨_,p,ou⟩ := cf_move g u
  exact detects_row detect g.1 ho na nb p ou h k

/-- Translate the second row to zero and use the projection foot
    on the reference axis. This constructs a crossing for any live
    transverse direction. -/
theorem cf_four_cross (g : cf_seed Q e o M) (nf : ¬ Origin Q f)
    (ef : sx_quiet Q e f) : Generation.Crossing Q e f := by
  have ho := (cf_empty g).1
  have ne := ex_live_e g.1 g.2.1
  have s := sx_graph g.1 ho ne
  have ax := gr_axes g.1 ho ne (g.2.2.1)
  have rot := gr_orient s g.2.2.2.1
  have z := (s.origin o).mp ho
  have n : ¬ Origin (Links (sx_edges Q e o)) e := fun h => ne ((s.origin e).mpr h)
  have test (k : X) : (∃ t, Radial (Links (sx_edges Q e o)) e t ∧
      Links (sx_edges Q e o) k t) ∨ sx_quiet (Links (sx_edges Q e o)) e k :=
    (ex_decide g.1 g.2.1 (g.2.2.1).1 k).imp (fun ⟨t,r,h⟩ =>
      ⟨t,(s.radial _ _).mp r,(s _ _).mp h⟩) (sc_transfer s).mp
  have hit := (test e).resolve_right fun quiet =>
    ho e (((ex_contact g.1 g.2.1 (g.2.2.1).1).2 _ _ g.2.1.2.1).mpr
      ((sc_transfer s).mpr quiet))
  intro x y
  obtain ⟨_,p,oy⟩ := cf_move g y
  obtain ⟨u,ux⟩ := p.onto x
  obtain ⟨w,fw,uw⟩ := gr_foot z n ax rot (fun h => nf ((s.origin f).mpr h))
    ((sc_transfer s).mp ef) test n hit u
  obtain ⟨v,wv⟩ := p.total w
  exact ⟨v,(p.compare ne ux wv).mp ((s.same _ _ _).mpr uw),
    flip ((p.compare nf oy wv).mp ((s.same _ _ _).mpr fw))⟩

/-- Turning a desired direction onto the original axis and pulling
    the crossing back supplies its transverse partner. -/
theorem cf_four_partner (g : cf_seed Q e o M) (nf : ¬ Origin Q f)
    (ef : sx_quiet Q e f) (cross : Generation.Crossing Q e f) (nk : ¬ Origin Q k) :
    ∃ l, ¬ Origin Q l ∧ Generation.Crossing Q k l ∧ sx_quiet Q k l := by
  have ho := (cf_empty g).1
  have ne := ex_live_e g.1 g.2.1
  obtain ⟨a,D,d,ka,ea⟩ := g.2.2.2.1 k
  have na : ¬ Origin Q a := fun z => nk ((d.origin ka).mpr z)
  obtain ⟨l,lf⟩ := d.right f
  refine ⟨l,fun z => nf ((d.origin lf).mp z),?_,?_⟩
  · intro x y
    obtain ⟨u,xu⟩ := d.left x
    obtain ⟨v,yv⟩ := d.left y
    obtain ⟨w,uw,wv⟩ := cross u v
    obtain ⟨z,zw⟩ := d.right w
    exact ⟨z,d.flip.same ka xu zw ((cf_four_change g ne na ea _ _).mpr uw),
      d.flip.same lf zw yv wv⟩
  have ez : Same Q e o f :=
    fun t rt => ⟨fun h => (ho t h).elim,fun h => (ef t rt h).elim⟩
  have az := (cf_four_change g ne na ea o f).mpr ez
  exact sn_move_quiet d.flip ka lf (fun t r h => ho t ((az t r).mpr h))

/-- A point with two occupied original projections supplies an
    oblique direction. The new transverse pair separates the two old
    directions. No step growth or contact with a particular opposite
    point is required. -/
theorem cf_four (g : cf_seed Q e o M) : Generation.Four Q := by
  have ho := (cf_empty g).1
  have ne := ex_live_e g.1 g.2.1
  obtain ⟨f,nf,ef⟩ := g.2.2.2.2
  have cross := cf_four_cross g nf ef
  have occupied (a : X) (na : ¬ Origin Q a) : ∃ x, Q x a := by
    have r := g.2.2.1
    obtain ⟨x,ax⟩ := ((ex_classify g.1 g.2.1 r.1 (fun _ h => ct_partner r h)
      g.2.2.2.1 a).2).resolve_left (fun eq => na (eq.symm ▸ ho))
    exact ⟨x,g.1 _ _ ax⟩
  obtain ⟨x,xe⟩ := occupied e ne
  obtain ⟨y,yf⟩ := occupied f nf
  obtain ⟨k,xk,ky⟩ := cross x y
  have ke := (xk e (.inl rfl)).mp xe
  have kf := (ky f (.inl rfl)).mpr yf
  have nk : ¬ Origin Q k := fun h => h e ke
  obtain ⟨l,nl,cut,kl⟩ := cf_four_partner g nf ef cross nk
  have s := sx_graph g.1 ho ne
  have ax := gr_axes g.1 ho ne (g.2.2.1)
  have rot := gr_orient s g.2.2.2.1
  have back {a b : X} (live : ¬ Origin Q b) (q : sx_quiet Q a b) : sx_quiet Q b a :=
    (sc_transfer s).mpr (sc_reverse ((s.origin o).mp ho) ax rot
      (fun z => live ((s.origin _).mpr z)) ((sc_transfer s).mp q))
  have first {a b : X} (q : sx_quiet Q a b) (hit : Q k b) : ¬ Aligned Q a k := by
    rintro ⟨t,r,row⟩
    exact q t r (g.1 _ _ ((row b).mpr hit))
  have last {a : X} (na : ¬ Origin Q a) (hit : Q k a) : ¬ Aligned Q a l := by
    intro al
    have lk := back nl kl
    have same : Same Q l o k :=
      fun t r => ⟨fun h => (ho t h).elim,fun h => (lk t r h).elim⟩
    exact ho a (((cf_four_change g na nl al o k).mp same a (.inl rfl)).mpr hit)
  exact ⟨e,f,k,l,ne,nf,nk,nl,cross,cut,
    cf_four_separate g ne nk (first ef kf),cf_four_separate g ne nl (last ne ke),
    cf_four_separate g nf nk (first (back nf ef) ke),cf_four_separate g nf nl (last nf kf)⟩

/-- The entire additive group on incidence rows is already present
    before ruling out a fixed point. It is independent of the polarity sign. -/
theorem cf_addition (g : cf_seed Q e o M) : SumLaws Q o := by
  have slides := cf_slides g
  have four := cf_four g
  have zero := (cf_empty g).1
  have ho : ∃ v, Origin Q v := ⟨o,zero⟩
  have rev := Generation.intrinsic_reversible ho slides four
  have pin {z : X} (s : SameRow Q o z) : z = o :=
    (cf_classify g _).1.mp (fun k h => zero k ((s k).mpr h))
  have both (x : X) : ∃ y, IntrinsicSum Q x y o ∧ IntrinsicSum Q y x o := by
    obtain ⟨y,v⟩ := rev.onto x o
    obtain ⟨z,w⟩ := rev.total y x
    have eq := pin (four_comm four zero rev.toProbeSum v w)
    exact ⟨y,v,eq ▸ w⟩
  have at_origin {T : X → X → X → Prop} {x y : X} (t : ProbeSum Q T)
      (v : IntrinsicSum Q x y o) : T x y o := by
    obtain ⟨z,w⟩ := t.total x y
    exact pin (Generation.intrinsic_single ho four v ⟨_,t,w⟩) ▸ w
  refine ⟨zero,slides,four,rev,fun s t => Generation.intrinsic_single ho four s t,
    fun a b u v => four_assoc four zero rev.toProbeSum a b u v,
    fun s t => four_comm four zero rev.toProbeSum s t,?_,both,?_,
    fun h g s t => Generation.sum_rows ho four h g s t,?_⟩
  · intro x y z u v l r eq k
    have back (nk : ¬ Origin Q k) : Q y k ↔ Q z k :=
      rev.back nk l r (fun w _ => eq w) k (Or.inl rfl)
    exact ⟨fun h => (back (fun o => o y (g.1 _ _ h))).mp h,
      fun h => (back (fun o => o z (g.1 _ _ h))).mpr h⟩
  · intro x k nk s
    obtain ⟨_,u,_⟩ := both x
    exact four_slide four zero u nk s
  intro x
  obtain ⟨y,u,v⟩ := both x
  exact ⟨y,fun t => ⟨at_origin t u,at_origin t v⟩⟩

theorem cf_pull (g : cf_seed Q e o N) (m : Generation.Parallel Q M) (fix : M o o)
    (xa : M x a) (yb : M y b) (zc : M z c) (s : IntrinsicSum Q a b c) :
    IntrinsicSum Q x y z := by
  obtain ⟨T,h,t⟩ := s
  let R := fun u v w => ∃ j k l, M u j ∧ M v k ∧ M w l ∧ T j k l
  refine ⟨R,⟨?_,?_,?_⟩,a,b,c,xa,yb,zc,t⟩
  · intro u v
    obtain ⟨j,mj⟩ := m.total u
    obtain ⟨k,mk⟩ := m.total v
    obtain ⟨l,out⟩ := h.total j k
    obtain ⟨_,ml⟩ := m.onto l
    exact ⟨_,j,k,l,mj,mk,ml,out⟩
  · intro u hu v
    obtain rfl := (cf_classify g _).1.mp hu
    obtain ⟨j,mj⟩ := m.total v
    exact ⟨⟨_,j,j,fix,mj,mj,(h.zero hu j).1⟩,⟨j,_,j,mj,fix,mj,(h.zero hu j).2⟩⟩
  · rintro k _ _ _ _ _ _ nk dx dy ⟨_,_,_,u,v,w,g⟩ ⟨_,_,_,u',v',w',g'⟩
    exact (m.compare nk w w').mpr
      (h.compatible nk ((m.compare nk u u').mp dx) ((m.compare nk v v').mp dy) g g')

theorem cf_linear (g : cf_seed Q e o M) (d : sc_pair Q U V)
    (xa : U x a) (yb : U y b) (zc : U z c) (s : IntrinsicSum Q x y z) :
    IntrinsicSum Q a b c :=
  cf_pull g (parallel_reverse (cf_pair g d).1) (cf_pair g d).2 xa yb zc s

end

/-! ## ReturnFrameNeg -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o a b c d h i j k l x y z w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open NativeIncidencePlane (Same)
open ScriptSign
variable {M : X → X → Prop}
variable {P T U V : X → X → Prop}

/-- Suppose two parallel motions agree at zero and have a second
    common output. If its two preimages have a common contact, the
    motions agree everywhere. There is no pinning of names off axis. -/
theorem cf_rigid_contact (g : cf_seed Q e o M) (p : Generation.Parallel Q P)
    (r : Generation.Parallel Q T) (oa : P o a) (oa' : T o a)
    (xb : P x b) (yb : T y b) (xt : Q x t) (yt : Q y t)
    (zu : P z u) (zv : T z v) : SameRow Q u v := by
  have j := parallel_join p r
  obtain ⟨i,xi,row⟩ := cf_aligned g j ⟨a,oa,oa'⟩ (x:=x) (y:=y) ⟨b,xb,yb⟩
  obtain rfl := xi.resolve_right (fun miss => miss ⟨t,xt,(row t).mpr yt⟩)
  obtain ⟨w,wu⟩ := r.onto u
  have zw := cf_centred g j ⟨a,oa,oa'⟩ (fun h => h t xt) (a:=x) (b:=y)
    ⟨b,xb,yb⟩ row (x:=z) (y:=w) ⟨u,zu,wu⟩
  exact dc_parallel_row g.1 r wu zv (fun k => (zw k).symm)

/-- Every centred parallel motion is already the first component of a
    paired motion. No action on columns is supplied. -/
theorem cf_rigid_pair (g : cf_seed Q e o M) (p : Generation.Parallel Q P)
    (oo : P o o) : ∃ V, sc_pair Q P V := by
  have live := ex_live_e g.1 g.2.1
  have z := (cf_empty g).1
  obtain ⟨a,ea⟩ := p.total e
  have ra := ct_aligned (fun (h : e=o) => live (h.symm ▸ z)) g.2.2.1 (cf_aligned g p oo ea)
  obtain ⟨⟨U,V,d,ua⟩,_⟩ := (g.2.2.1.2 a ra).resolve_left
    (fun h => live ((cf_live g p oo ea).mpr (h.symm ▸ z)))
  obtain ⟨r,ro⟩ := cf_pair g d
  obtain ⟨k,ek⟩ := ((cf_classify g e).2).resolve_left (fun eq => live (eq.symm ▸ z))
  have cmp {x y t} (xy : P x y) (xt : U x t) : SameRow Q y t :=
    cf_rigid_contact g p r oo ro ea ua ek ek xy xt
  refine ⟨V,⟨p.total,p.onto,?_⟩,d.2.1,?_⟩
  · intro x y xy k
    obtain ⟨t,xt⟩ := d.1.1 x
    exact (d.1.2.2 xt k).trans (fc_aligned (cmp xy xt)).symm
  intro x y u v xu yv
  obtain ⟨t,xt⟩ := d.1.1 x
  exact (d.2.2 xt yv).trans (cmp xu xt v).symm

/-- Zero has one name. Commutativity on rows thus reverses an
    opposite exactly, even when the other points have repeated names. -/
theorem cf_neg_symm (g : cf_seed Q e o M) (xy : po_neg Q o x y) : po_neg Q o y x := by
  have l := cf_addition g
  obtain ⟨z,yx⟩ := l.reversible.total y x
  have z0 := (cf_classify g z).1.mp (fun t h => l.origin t ((l.comm xy yx t).mpr h))
  exact z0 ▸ yx

theorem cf_neg_parallel (g : cf_seed Q e o M) :
    Generation.Parallel Q (po_neg Q o) ∧ po_neg Q o o o := by
  have l := cf_addition g
  have r := l.reversible
  refine ⟨⟨fun x => r.onto x o,fun y => (r.onto y o).imp fun _ => cf_neg_symm g,?_⟩,
    (r.zero l.origin o).1⟩
  intro k x y u v nk xu yv
  have step {a b c d : X} (ac : po_neg Q o a c) (bd : po_neg Q o b d)
      (s : Same Q k a b) : Same Q k c d := by
    obtain ⟨w,ad⟩ := r.total a d
    exact r.back nk ac ad (r.compatible nk (flip s) ident bd ad)
  exact ⟨step xu yv,step (cf_neg_symm g xu) (cf_neg_symm g yv)⟩

/-- The other component can also be read backwards. The union with
    its reverse keeps both outputs available on their original names. -/
theorem cf_neg_partner (g : cf_seed Q e o M) :
    ∃ V, sc_pair Q V (po_neg Q o) ∧ ∀ {x y}, V x y → V y x := by
  obtain ⟨p,oo⟩ := cf_neg_parallel g
  obtain ⟨V,v⟩ := cf_rigid_pair g p oo
  have d := sc_swap g.1 v
  refine ⟨fun x y => V x y ∨ V y x,⟨⟨?_,?_,?_⟩,d.2.1,?_⟩,fun h => h.elim Or.inr Or.inl⟩
  · exact fun x => (d.1.1 x).imp fun _ => Or.inl
  · exact fun y => (d.1.2.1 y).imp fun _ => Or.inl
  · rintro x y (xy|yx) k
    · exact d.1.2.2 xy k
    exact (d.1.2.2 yx k).symm
  rintro x y u v (xu|ux) yv
  · exact d.2.2 xu yv
  exact (d.2.2 ux (cf_neg_symm g yv)).symm

/-- An interchange fixes the sum of its endpoints. If this is a live
    row, the entire action is stationary and so is its paired action. -/
theorem cf_neg_equal (g : cf_seed Q e o M) (d : sc_pair Q V (po_neg Q o))
    (xy : V x y) (yx : V y x) (xz : po_neg Q o x z) : SameRow Q y z := by
  have l := cf_addition g
  obtain ⟨s,sum⟩ := l.reversible.total x y
  rcases (cf_classify g s).2 with eq|⟨k,sk⟩
  · subst s
    exact l.cancel sum xz (fun _ => Iff.rfl)
  obtain ⟨w,sw⟩ := d.1.1 s
  have fixed := l.comm sum (cf_linear g d xy yx sw sum)
  obtain ⟨p,oo⟩ := cf_pair g d
  have all {i j : X} (ij : V i j) : SameRow Q i j :=
    cf_centred g p oo (fun h => h k sk) sw fixed ij
  intro t
  obtain ⟨u,ut⟩ := p.onto t
  have xt : Q x t ↔ Q z t := by
    have tx := (all ut x).symm.trans (d.2.2 ut xz)
    exact ⟨fun h => g.1 _ _ (tx.mp (g.1 _ _ h)),fun h => g.1 _ _ (tx.mpr (g.1 _ _ h))⟩
  exact (all xy t).symm.trans xt

/-- The opposite on the two ends of each incidence is the same
    intrinsic relation. The base may still have a stationary point. -/
theorem cf_opposite (g : cf_seed Q e o M) : po_map Q o := by
  obtain ⟨V,d,rev⟩ := cf_neg_partner g
  refine ⟨⟨d.2.1,d.2.1,?_⟩,fun h => cf_neg_symm g h⟩
  intro x y u v xu yv
  obtain ⟨t,xt⟩ := d.1.1 x
  exact (d.2.2 xt yv).trans (cf_neg_equal g d xt (rev xt) xu v)

/-- The intrinsic addition just derived supplies a parallel motion with
    no stationary row. This claim needs only that the increment is live. -/
theorem cf_translate (g : cf_seed Q e o M) (na : ¬ Origin Q a) :
    Generation.Parallel Q (IntrinsicSum Q a) ∧ IntrinsicSum Q a o a ∧
    ∀ x y, IntrinsicSum Q a x y → ¬ SameRow Q x y := by
  have law := cf_addition g
  have r := law.reversible
  refine ⟨⟨r.total a,r.onto a,fun n l h =>
    ⟨fun t => r.compatible n ident t l h,r.back n l h⟩⟩,(r.zero law.origin a).2,?_⟩
  intro x y sum row
  obtain ⟨v,vx⟩ := r.total x a
  have same := law.cancel vx (r.zero law.origin x).2
    (fun t => (law.comm vx sum t).trans (row t).symm)
  exact na (fun t h => law.origin t ((same t).mp h))

end

/-! ## ReturnFrameRead -/
section
open NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e o a h k x y z u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open NativeIncidencePlane (Same)
open ScriptSign
variable {M : X → X → Prop}
variable (g : cf_seed Q e o M) (p : po_map Q o)
include g p

theorem cf_read (yz : po_neg Q o y z) : po_flip Q o x y ↔ Q x z :=
  rb_hit g.1 p.1 yz x

theorem cf_sym : ∀ x y, po_flip Q o x y → po_flip Q o y x := by
  rintro x y ⟨v,yv,xv⟩
  obtain ⟨u,xu⟩ := p.1.1.1 x
  exact ⟨u,xu,(p.1.2.2 (p.2 yv) xu).mp (g.1 _ _ xv)⟩

theorem cf_org : Origin (po_flip Q o) x ↔ Origin Q x := by
  constructor
  · intro h y xy
    obtain ⟨t,yt⟩ := p.1.1.1 y
    exact h t ((cf_read g p (p.2 yt)).mpr xy)
  rintro h y ⟨z,_,xz⟩
  exact h z xz

theorem cf_ray : Radial (po_flip Q o) x y ↔ Radial Q x y := by
  apply or_congr Iff.rfl
  apply not_congr
  constructor
  · rintro ⟨z,xz,yz⟩
    obtain ⟨t,zt⟩ := p.1.1.1 z
    exact ⟨t,(cf_read g p zt).mp xz,(cf_read g p zt).mp yz⟩
  rintro ⟨t,xt,yt⟩
  obtain ⟨z,tz⟩ := p.1.1.1 t
  exact ⟨z,⟨t,p.2 tz,xt⟩,t,p.2 tz,yt⟩

theorem cf_rows : SameRow (po_flip Q o) x y ↔ SameRow Q x y := by
  constructor
  · intro r z
    obtain ⟨t,zt⟩ := p.1.1.1 z
    exact (cf_read g p (p.2 zt)).symm.trans
      ((r t).trans (cf_read g p (p.2 zt)))
  intro r z
  obtain ⟨t,zt⟩ := p.1.1.1 z
  exact (cf_read g p zt).trans ((r t).trans (cf_read g p zt).symm)

theorem cf_ali : Aligned (po_flip Q o) x y ↔ Aligned Q x y :=
  exists_congr fun _ => and_congr (cf_ray g p) (cf_rows g p)

/-- Any radial column has an opposite that is itself radial. Its
    original name may be repeated elsewhere. -/
theorem cf_radial (rx : Radial Q k x) : ∃ y, po_neg Q o x y ∧ Radial Q k y := by
  obtain ⟨u,xu⟩ := p.1.1.1 x
  obtain ⟨y,ry,s⟩ := (p.1.1.2.2 xu k).mp ⟨x,rx,fun _ => Iff.rfl⟩
  obtain ⟨z,t⟩ := (cf_addition g).reversible.total x y
  have zero : Origin Q z := by
    intro a za
    have na : ¬ Origin Q a := fun h => h z (g.1 _ _ za)
    have row := (cf_addition g).reversible.compatible na ident (fun k _ => s k) t xu
    exact (cf_empty g).1 a ((row a (.inl rfl)).mp za)
  exact ⟨y,((cf_classify g z).1.mp zero) ▸ t,ry⟩

theorem cf_same : Same (po_flip Q o) k x y ↔ Same Q k x y := by
  constructor
  · intro r z rz
    obtain ⟨t,zt,rt⟩ := cf_radial g p rz
    exact (cf_read g p (p.2 zt)).symm.trans
      ((r t ((cf_ray g p).mpr rt)).trans (cf_read g p (p.2 zt)))
  intro r z rz
  obtain ⟨t,zt,rt⟩ := cf_radial g p ((cf_ray g p).mp rz)
  exact (cf_read g p zt).trans ((r t rt).trans (cf_read g p zt).symm)

theorem cf_quiet : sx_quiet (po_flip Q o) k x ↔ sx_quiet Q k x := by
  constructor
  · intro r z rz xz
    obtain ⟨t,zt,rt⟩ := cf_radial g p rz
    exact r t ((cf_ray g p).mpr rt) ⟨z,p.2 zt,xz⟩
  intro r z rz xz
  obtain ⟨t,zt,rt⟩ := cf_radial g p ((cf_ray g p).mp rz)
  exact r t rt ((cf_read g p zt).mp xz)

end

/-! ## ReturnExposureSeparation -/
section
open NativeIncidencePlane (Origin)
open PencilMoves (zero_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e o a b c d h j k l m x y z w u t : X}
open OrbitTest
open RayCycle Temperature Ordered
open NativeIncidencePlane (Same)
open ScriptSign
variable {D : X → X → Prop}
variable {M N : X → X → Prop}
variable {s g : X}

/-- A change invisible to all probes transverse to the axis cannot
    turn a pair of axial points into two distinct directions. -/
theorem ev_axial_closed (g : sc_base Q e o) (ax : pj_axis Q e o)
    (s : ev_step Q x y u) (ex : Aligned Q e x) (ey : Aligned Q e y) :
    Aligned Q e u := by
  obtain ⟨a,b,P,ra,q,p,oa,bu⟩ := ev_residual g ax u
  have zero := g.2.2.1
  have step := sc_step g.1 zero g.2.2.2.1
    (sc_position (sx_graph g.1 zero (sc_live g.1 g.2.2.2.1)) g.2.2.2.2.1) (pj_axes g ax)
  have z : Origin Q b := by
    intro w hit
    have nb : ¬ Origin Q b := fun h => h w hit
    have be := (sx_reverse g.1 zero step q nb).1
    have by' : sx_quiet Q b y :=
      fun t rt h => be _ rt ((ev_axial g ax ey b be t rt).mp h)
    have xe := ev_axial g ax ex b be
    have ae := ev_axial g ax ⟨a,ra,fun _ => Iff.rfl⟩ b be
    have xu := s b by'
    have au : Same Q b a u :=
      fun t rt => (ae t rt).trans ((xe t rt).symm.trans (xu t rt))
    have ob := (p.compare nb oa bu).mpr au
    exact nb ((ev_anisotropy g ax b).mp
      (fun t rt h => zero t ((ob t rt).mpr h)))
  exact ⟨a,ra,dc_parallel_row g.1 p oa bu
    (fun t => ⟨fun h => (zero _ h).elim,fun h => (z _ h).elim⟩)⟩

theorem ev_change (d : Bridge Q Q D) (xa : D x a) (yb : D y b)
    (uc : D u c) (s : ev_step Q x y u) : ev_step Q a b c := by
  intro k q t rt
  obtain ⟨j,jk⟩ := d.right k
  obtain ⟨l,lt,_,rl⟩ := d.flip.ray jk rt
  have eq := s j (sn_move_quiet d.flip jk yb q) l rl
  exact (d.edge xa lt).symm.trans (eq.trans (d.edge uc lt))

/-- Move the fixed point to the reference direction and then use
    axial closure. This proof does not use a chart or a dimension bound. -/
theorem ev_alignment (g : sc_base Q e o) (ax : pj_axis Q e o) (s : ev_step Q x y u)
    (a : Aligned Q x y) : Aligned Q u y := by
  obtain ⟨b,D,m,yb,eb⟩ := g.2.2.2.2.1 y
  have d := ev_bridge g.1 m
  obtain ⟨l,xl⟩ := d.left x
  obtain ⟨c,uc⟩ := d.left u
  have h := sx_graph g.1 g.2.2.1 (sc_live g.1 g.2.2.2.1)
  rcases (pj_axes g ax).1 b ((aligned_change h e b).mp eb) with bo|⟨M,N,p,mb⟩
  · have by' : Origin Q b := bo.symm ▸ g.2.2.1
    exact ⟨_,zero_axis ((d.origin yb).mpr by'),fun _ => Iff.rfl⟩
  have bl := four_aligned d yb xl (total_aligned_flip a)
  have el := (aligned_change h _ _).mpr (total_on_axis p mb ((aligned_change h _ _).mp bl))
  have ec := ev_axial_closed g ax (ev_change d xl yb uc s) el eb
  have bc := (aligned_change h _ _).mpr
    ((p.1.2.2 mb c).mp ((aligned_change h _ _).mp (total_aligned_flip ec)))
  exact four_aligned d.flip uc yb bc

end

/-! ## ReturnExposureRank -/
section
open NativeIncidencePlane (Radial)
open PencilMoves (zero_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b h i k m x y z u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {M : X → X → Prop}
variable {s g : X}

/-- Every comparison can be made with the same first input. The
    second input may depend on the comparison. -/
def ev_cover (Q : X → X → Prop) (e : X) :=
  ∀ x y, ∃ v, ev_link Q x y e v

/-- One unit reading is unambiguous. The other input may be any point. -/
def ev_unit (Q : X → X → Prop) (e : X) :=
  ∃ b, ∀ z, Radial Q e z → ev_link Q e b z b → z=e

theorem ev_outside (g : sc_base Q e o) (ax : pj_axis Q e o) (pin : ev_unit Q e) :
    ∃ b, ¬ Aligned Q e b := by
  obtain ⟨b,s⟩ := pin
  refine ⟨b,fun a => ?_⟩
  have be : ev_link Q e b e e := fun _ h => h.2.1 e b e (ev_axial g ax a)
  have ob : ev_link Q o b b b := by
    intro A h
    refine h.1 o b b ?_
    intro k q t rt
    exact ⟨fun r => (g.2.2.1 _ r).elim,fun r => (q t rt r).elim⟩
  have eq := s o (zero_axis g.2.2.1) (ev_trans be (ev_trans (ev_flat Q e b) (ev_reverse ob)))
  exact sc_live g.1 g.2.2.2.1 (eq ▸ g.2.2.1)

/-- Test a comparison by whether simultaneous silence on the
    reference line forces alignment. This is invariant under either
    change, even before any arithmetic has been reconstructed. -/
theorem ev_quiet_test (g : sc_base Q e o) (ax : pj_axis Q e o) :
    ev_test Q (fun x y => sx_quiet Q e x → sx_quiet Q e y → Aligned Q x y) := by
  refine ⟨?_,?_,fun _ _ _ _ _ => ⟨_,.inl rfl,fun _ => Iff.rfl⟩⟩
  · intro x y u s old qu qy
    exact ev_alignment g ax s (old (fun t rt hit => qu t rt ((s e qy t rt).mp hit)) qy)
  intro x y v s old qx qv
  exact total_aligned_flip (ev_alignment g ax s (total_aligned_flip
    (old qx (fun t rt hit => qv t rt ((s e qx t rt).mp hit)))))

theorem ev_transverse (g : sc_base Q e o) (ax : pj_axis Q e o) (all : ev_cover Q e)
    (a : sx_quiet Q e x) (b : sx_quiet Q e y) : Aligned Q x y := by
  obtain ⟨_,r⟩ := all x y
  have ne := sc_live g.1 g.2.2.2.1
  exact ev_reverse r _ (ev_quiet_test g ax)
    (fun q => (ne ((ev_anisotropy g ax e).mp q)).elim) a b

/-- One reference and one reproducible unit force a transverse
    direction and exhaust all the remaining silent points. -/
theorem ev_plane (g : sc_base Q e o) (ax : pj_axis Q e o)
    (all : ev_cover Q e) (pin : ev_unit Q e) :
    ∃ i, Spine Q e i o ∧ Anchor Q e := by
  obtain ⟨_,off⟩ := ev_outside g ax pin
  obtain ⟨f,nf,ef⟩ := ev_off g ax off
  have reach : sx_reach Q e f :=
    fun x => (g.2.2.2.2.2 x).imp id (fun h => ev_transverse g ax all ef h)
  have axes := pj_axes g ax
  obtain ⟨sym,thin,zero,sh,turn,_⟩ := g
  have s := sx_graph sym zero (sc_live sym sh)
  have rot := sc_position s turn
  obtain ⟨M,a,m,ao,oe,ae,keep⟩ := sc_step sym zero sh rot axes
  have sl : Slide Q f M := ⟨m,fun {x y} => keep f ef nf x y⟩
  exact sc_spine sym zero thin s axes rot sl oe ao ae reach

end

/-! ## ReturnExposureUnit -/
section
open NativeIncidencePlane (Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c h i x y z w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {s g : X}

theorem ev_rows (a : SameRow Q x u) (b : SameRow Q y v) : ev_link Q x y u v :=
  fun _ h s => h.2.1 u y v (fun _ _ t _ => b t)
    (h.1 x y u (fun _ _ t _ => a t) s)

theorem ev_radial (p : Spine Q e f o) (ra : Radial Q e a) :
    ProjectiveScale Q e a e a :=
  (p.incidence.projective_scale p.moves _ _ _).mpr
    ⟨ra,_,_,_,_,p.row_zero (.inl rfl),p.unit_right ra,p.times_zero_right ra,p.row_zero ra⟩

/-- No condition at any of the other readings is required. Carry a
    loop based at the recovered frame to the single calibrated pair. -/
theorem ev_commute (p : Spine Q e f o) (pin : ev_unit Q e) : Abelian Q e f := by
  obtain ⟨b,test⟩ := pin
  apply panel_abelian p
  rintro z ⟨x,y,u,v,gx,gy,gu,gv,path⟩
  have r := ev_trans (ev_rows (p.labels (p.row_zero (.inl rfl)) gx)
    (p.labels (p.incidence.mark p.origin) gy)) ((ev_path p).mpr path)
  have s := ev_trans r (ev_rows (p.labels gu (p.row_zero gu.1))
    (p.labels gv (p.incidence.mark p.origin)))
  have bf := ev_mark_map p e b
  exact test z gu.1 (ev_natural p (ev_pull_change p e b) s
    (ev_axis_map p (ev_radial p (.inl rfl)) b) bf (ev_axis_map p (ev_radial p gu.1) b) bf)

theorem ev_unit_iff (p : Spine Q e f o) : ev_unit Q e ↔ Abelian Q e f := by
  refine ⟨ev_commute p,fun c => ⟨f,?_⟩⟩
  intro z rz s
  exact (panel_pin_iff p).mpr c z
    ⟨_,_,_,_,p.row_zero (.inl rfl),p.incidence.mark p.origin,p.row_zero rz,
      p.incidence.mark p.origin,(ev_path p).mp s⟩

theorem ev_cover_of (p : Spine Q e f o) : ev_cover Q e := by
  intro x y
  obtain ⟨z,rz,v⟩ := strip_total p x y
  obtain ⟨_,_,_,b,gi,gj,gk,_,w⟩ := panel_right p (p.unit_right rz)
  exact ⟨b,ev_trans ((ev_path p).mpr v)
    (ev_trans (ev_rows (p.labels (p.row_zero rz) gi) (p.labels (p.incidence.mark p.origin) gj))
      (ev_trans ((ev_path p).mpr w)
        (ev_rows (p.labels gk (p.row_zero (.inl rfl))) (fun _ => Iff.rfl))))⟩

/-- The same probe relation controls dimension and scalar commutation. -/
def ev_input (Q : X → X → Prop) (e o : X) :=
  sc_base Q e o ∧ pj_axis Q e o ∧ ev_cover Q e ∧ ev_unit Q e

/-- Reconstruct directly. Only the converse needs the older axial
    construction via returning tables. -/
theorem ev_forward (h : ev_input Q e o) : ∃ f, Start Q e f o := by
  obtain ⟨g,ax,all,pin⟩ := h
  obtain ⟨i,p,anc⟩ := ev_plane g ax all pin
  obtain ⟨_,_,z,_,neg,hit⟩ := anc
  exact ⟨i,weak_sketch_iff.mpr p,(commute_abelian p).mpr (ev_commute p pin),
    (contact_iff p).mpr ⟨_,_,z,neg,hit⟩⟩

end

/-! ## ReturnExposureEffect -/
section
open NativeIncidencePlane (Radial Times)
open PencilMoves (product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c i j l m x y z u v t : X}
open NativeIncidenceDiagram (Area)
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {s : X}

/-- Two changes reproduce exactly the same observations on all ordered
    pairs. M acts simultaneously, D and T in their respective slots. -/
def ev_effect (Q M D T : X → X → Prop) :=
  ∀ {x y u v r s}, M x u → M y v → D x r → T y s → ev_link Q u v r s

/-- Measure a change by its effect on the first input with the second
    input held fixed. The reference only names the resulting scale. -/
def ev_measure (Q M : X → X → Prop) (e z : X) :=
  ∃ D, Dilation Q D ∧ D e z ∧ ev_effect Q M D Eq

theorem ev_area (p : Spine Q e f o) (ab : Abelian Q e f)
    (a : Area Q e f x y z) (b : Area Q e f u v t) :
    ev_link Q x y u v ↔ z=t :=
  (ev_path p).trans (shear_class p ab ((strip_iff p ab _ _ _).mpr a)
    ((strip_iff p ab _ _ _).mpr b))

theorem ev_factor (p : Spine Q e f o) (a : Area Q e f x y z) :
    Radial Q e z := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,s⟩ := a
  exact ((p.incidence.projective_plus p.moves _ _ _).mpr s).2.1

/-- A substitution with the given images of the two axes acts by one
    multiplier on every pair. The zero and dependent cases are included. -/
theorem ev_area_map (p : Spine Q e f o) (ab : Abelian Q e f) (m : ev_pull Q M)
    (mi : M e i) (mj : M f j) (ar : Area Q e f i j z)
    (mx : M x u) (my : M y v) (a : Area Q e f x y b) (prod : Times Q e f b z c) :
    Area Q e f u v c := by
  obtain ⟨l,ml⟩ := m.1 b
  have r := ((strip_iff p ab _ _ _).mpr a).2
  have act := ev_natural p m ((ev_path p).mpr r) mx my ml mj
  have bl := ev_pull_scale p m mi ml (ev_radial p (ev_factor p a))
  have bc := (p.incidence.projective_scale p.moves b z c).mpr
    ⟨(product_axes prod).1,_,_,_,_,p.row_zero (product_axes prod).2,prod,
      p.times_zero_right (product_axes prod).1,p.row_zero (product_axis prod)⟩
  exact ((ev_path p).mp (ev_reverse act)).area p ab (area_scale_first p ar bl bc)

theorem ev_total_area (p : Spine Q e f o) (ab : Abelian Q e f) (x y : X) :
    ∃ z, Area Q e f x y z := by
  obtain ⟨z,t⟩ := strip_total p x y
  exact ⟨z,(strip_iff p ab _ _ _).mp t⟩

theorem ev_scaled_axis (p : Spine Q e f o) (prod : Times Q e f a b c) :
    ProjectiveScale Q e a b c :=
  (p.incidence.projective_scale p.moves a b c).mpr
    ⟨(product_axes prod).1,_,_,_,_,p.row_zero (product_axes prod).2,prod,
      p.times_zero_right (product_axes prod).1,p.row_zero (product_axis prod)⟩

end

/-! ## ReturnExposureScale -/
section
open NativeIncidencePlane (Times)
open PencilMoves (product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h i j m x y z w u v : X}
open NativeIncidenceDiagram (Area)
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M N : X → X → Prop}
variable {s : X}

/-- Compare the action with two independent changes of scale.
    For fixed D and T it suffices to test the reference pair. -/
theorem ev_effect_iff (p : Spine Q e f o) (ab : Abelian Q e f) (m : ev_pull Q M)
    (mi : M e i) (mj : M f j) (dil : Dilation Q D) (de : D e a)
    (line : Dilation Q N) (ne : N e b) (prod : Times Q e f b a c) :
    ev_effect Q M D N ↔ Area Q e f i j c := by
  have eval {x y u v z w} (dx : D x u) (ny : N y v)
      (base : Area Q e f x y z) (val : Times Q e f z c w) : Area Q e f u v w := by
    have sc := (ev_scale_iff p dil de).mp (show ev_apply Q D x u from
      ⟨_,dx,fun _ => Iff.rfl⟩)
    have sd := (ev_scale_iff p line ne).mp (show ev_apply Q N y v from
      ⟨_,ny,fun _ => Iff.rfl⟩)
    obtain ⟨_,az⟩ := p.product sc.1 (ev_factor p base)
    obtain ⟨_,last⟩ := p.product sd.1 (product_axis az)
    have eq := p.incidence.rays.single (p.associate prod az last) (ab val)
    exact eq ▸ area_scale_second p ab (area_scale_first p base sc (ev_scaled_axis p az))
      sd (ev_scaled_axis p last)
  constructor
  · intro h
    obtain ⟨_,nf⟩ := line.total f
    have ar := eval de nf (unit_area p) (p.unit_left (product_axis prod))
    exact ((ev_path p).mp (ev_reverse (h mi mj de nf))).area p ab ar
  intro ar x y u v r s mx my dx ny
  obtain ⟨_,base⟩ := ev_total_area p ab x y
  obtain ⟨_,val⟩ := p.product (ev_factor p base) (product_axis prod)
  exact (ev_area p ab (ev_area_map p ab m mi mj ar mx my base val)
    (eval dx ny base val)).mpr rfl

theorem ev_measure_iff (p : Spine Q e f o) (ab : Abelian Q e f) (m : ev_pull Q M)
    (mi : M e i) (mj : M f j) : ev_measure Q M e z ↔ Area Q e f i j z := by
  constructor
  · rintro ⟨_,d,de,h⟩
    exact (ev_effect_iff p ab m mi mj d de (identity_dilation Q) rfl
      (p.unit_left (d.ray de))).mp h
  intro ar
  obtain ⟨_,d,de⟩ := p.moves.dilations _ (ev_factor p ar)
  exact ⟨_,d,de,(ev_effect_iff p ab m mi mj d de (identity_dilation Q) rfl
    (p.unit_left (ev_factor p ar))).mpr ar⟩

theorem ev_uniform (p : Spine Q e f o) (ab : Abelian Q e f) (m : ev_pull Q M) :
    AxisValue Q e (ev_measure Q M e) := by
  obtain ⟨i,mi⟩ := m.1 e
  obtain ⟨j,mj⟩ := m.1 f
  obtain ⟨a,ar⟩ := ev_total_area p ab i j
  exact ⟨a,ev_factor p ar,(ev_measure_iff p ab m mi mj).mpr ar,
    fun _ h => area_single p ((ev_measure_iff p ab m mi mj).mp h) ar⟩

/-- Uniformity across the two slots exchanges the rank-one reading
    for the square of the common reading. -/
theorem ev_both (p : Spine Q e f o) (ab : Abelian Q e f) (m : ev_pull Q M)
    (dil : Dilation Q D) (de : D e a) (aa : Times Q e f a a z) :
    ev_effect Q M D D ↔ ev_measure Q M e z := by
  obtain ⟨i,mi⟩ := m.1 e
  obtain ⟨j,mj⟩ := m.1 f
  exact (ev_effect_iff p ab m mi mj dil de dil de aa).trans (ev_measure_iff p ab m mi mj).symm

end

/-! ## ReturnExposureSample -/
section
open NativeIncidencePlane (Origin Radial Times)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b d h i j m x y z u v t : X}
open NativeIncidenceDiagram (Area)
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}

/-- On one ordered pair it suffices to find some common rescaling
    reproducing its observation. The scale can depend on the pair. -/
def ev_fit (Q M : X → X → Prop) (x y : X) :=
  ∃ u v D r t, M x u ∧ M y v ∧ Dilation Q D ∧ D x r ∧ D y t ∧ ev_link Q u v r t

theorem ev_live_area (p : Spine Q e f o) (ab : Abelian Q e f)
    (cal : ∀ z, Radial Q e z → ev_link Q e b z b → z=e)
    (base : Area Q e f e b t) : ¬ Origin Q t := by
  intro z
  obtain rfl := p.pin z
  have first := ev_radial p (zero_axis p.origin)
  have ar := area_scale_first p base first (ev_scaled_axis p (p.times_zero_left (zero_axis p.origin)))
  have eq := cal _ (zero_axis p.origin) ((ev_area p ab base ar).mpr rfl)
  exact p.unit (eq ▸ p.origin)

/-- A match on one calibrated pair already supplies a square root
    of the effect on all pairs. -/
theorem ev_sample (p : Spine Q e f o) (ab : Abelian Q e f)
    (cal : ∀ z, Radial Q e z → ev_link Q e b z b → z=e)
    (m : ev_pull Q M) (h : ev_measure Q M e z) (fit : ev_fit Q M e b) :
    ∃ a, Times Q e f a a z := by
  obtain ⟨i,v,_,a,j,mi,mv,d,de,db,vv⟩ := fit
  obtain ⟨_,mf⟩ := m.1 f
  obtain ⟨t,base⟩ := ev_total_area p ab e b
  have rt := ev_factor p base
  have ra := d.ray de
  have measure := (ev_measure_iff p ab m mi mf).mp h
  obtain ⟨_,tz⟩ := p.product rt (ev_factor p measure)
  have first := ev_area_map p ab m mi mf measure mi mv base tz
  obtain ⟨_,aa⟩ := p.product ra ra
  obtain ⟨_,at'⟩ := p.product ra rt
  obtain ⟨_,a_at⟩ := p.product ra (product_axis at')
  have left := area_scale_first p base (ev_radial p ra) (ev_scaled_axis p at')
  have sc := (ev_scale_iff p d de).mp (show ev_apply Q _ b j from ⟨_,db,fun _ => Iff.rfl⟩)
  have second := area_scale_second p ab left sc (ev_scaled_axis p a_at)
  have eq := (ev_area p ab first second).mp vv
  have same := p.cancel_right (ev_live_area p ab cal base)
    (p.associate aa at' a_at) (eq ▸ ab tz)
  exact ⟨_,same ▸ aa⟩

end

/-! ## ReturnExposureSite -/
section
variable {X : Type} {Q : X → X → Prop}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}

def ev_shared (Q : X → X → Prop) :=
  ∀ M, ev_pull Q M → ∃ D, Dilation Q D ∧ ev_effect Q M D D

end

/-! ## ReturnExposureRoots -/
section
open NativeIncidencePlane (Radial Times)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b d h m z w v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}

theorem ev_both_iff (p : Spine Q e f o) (ab : Abelian Q e f) (m : ev_pull Q M)
    (h : ev_measure Q M e z) :
    (∃ D, Dilation Q D ∧ ev_effect Q M D D) ↔ ∃ a, Times Q e f a a z := by
  constructor
  · rintro ⟨D,d,t⟩
    obtain ⟨a,de⟩ := d.total e
    obtain ⟨w,aa⟩ := p.product (d.ray de) (d.ray de)
    have v := (ev_both p ab m d de aa).mp t
    obtain ⟨_,_,_,un⟩ := ev_uniform p ab m
    exact ⟨a,((un w v).trans (un z h).symm) ▸ aa⟩
  rintro ⟨a,aa⟩
  obtain ⟨_,d,de⟩ := p.moves.dilations _ (product_axes aa).1
  exact ⟨_,d,(ev_both p ab m d de aa).mpr h⟩

theorem ev_from_squares (p : Spine Q e f o) (ab : Abelian Q e f)
    (sq : ∀ a, Radial Q e a → ∃ b, Times Q e f b b a) : ev_shared Q := by
  intro M m
  obtain ⟨z,rz,v,_⟩ := ev_uniform p ab m
  exact (ev_both_iff p ab m v).mpr (sq _ rz)

/-- Each axial target occurs as the observation of a substitution.
    No nonzero restriction is needed. -/
theorem ev_range (p : Spine Q e f o) (ab : Abelian Q e f) (ra : Radial Q e a) :
    ∃ M, ev_pull Q M ∧ ev_measure Q M e a := by
  have m := ev_pull_change p a f
  have sc := ev_scaled_axis p (p.unit_left ra)
  have ar := area_scale_first p (unit_area p) (ev_radial p ra) (ev_radial p ra)
  exact ⟨_,m,(ev_measure_iff p ab m (ev_axis_map p sc f) (ev_mark_map p a f)).mpr ar⟩

theorem ev_square_iff (p : Spine Q e f o) (ab : Abelian Q e f) :
    ev_shared Q ↔ ∀ a, Radial Q e a → ∃ b, Times Q e f b b a := by
  refine ⟨fun h a ra => ?_,ev_from_squares p ab⟩
  obtain ⟨_,m,v⟩ := ev_range p ab ra
  exact (ev_both_iff p ab m v).mp (h _ m)

end

/-! ## ReturnExposureUndo -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e f o b d i j m x y z u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}

/-- After the change, rescale the first output to recover every
    original ordered-pair observation. At collapse use the origin. -/
def ev_undo (Q M : X → X → Prop) (e z : X) :=
  (Origin Q z ∧ ev_measure Q M e z) ∨
  ∃ D, Dilation Q D ∧ D e z ∧
    ∀ {x y u v t}, M x u → M y v → D u t → ev_link Q t v x y

theorem ev_undo_iff (p : Spine Q e f o) (ab : Abelian Q e f) (m : ev_pull Q M)
    (value : ev_measure Q M e d) :
    ev_undo Q M e z ↔ NativeIncidencePlane.Reciprocal Q e f d z := by
  obtain ⟨i,mi⟩ := m.1 e
  obtain ⟨j,mj⟩ := m.1 f
  have ar := (ev_measure_iff p ab m mi mj).mp value
  have rd := ev_factor p ar
  constructor
  · rintro (⟨zero,v⟩|⟨_,dil,de,back⟩)
    · have eq := area_single p ar ((ev_measure_iff p ab m mi mj).mp v)
      exact .inl ⟨eq.symm ▸ zero,zero⟩
    obtain ⟨_,di⟩ := dil.total i
    obtain ⟨_,zd⟩ := p.product (dil.ray de) rd
    have sc := (ev_scale_iff p dil de).mp (show ev_apply Q _ i _ from
      ⟨_,di,fun _ => Iff.rfl⟩)
    have eq := (ev_area p ab (area_scale_first p ar sc (ev_scaled_axis p zd))
      (unit_area p)).mp (back mi mj di)
    exact .inr (eq ▸ ab zd)
  rintro (⟨od,oz⟩|dz)
  · have eq := (p.pin od).trans (p.pin oz).symm
    exact .inl ⟨oz,eq ▸ value⟩
  obtain ⟨D,dil,de⟩ := p.moves.dilations _ (product_axes dz).2
  refine .inr ⟨D,dil,de,?_⟩
  intro x y u v t mx my du
  obtain ⟨b,base⟩ := ev_total_area p ab x y
  obtain ⟨_,bd⟩ := p.product (ev_factor p base) rd
  have out := ev_area_map p ab m mi mj ar mx my base bd
  have sc := (ev_scale_iff p dil de).mp (show ev_apply Q D u t from
    ⟨_,du,fun _ => Iff.rfl⟩)
  have undo := ab (p.associate bd dz (p.unit_right (ev_factor p base)))
  exact (ev_area p ab (area_scale_first p out sc (ev_scaled_axis p undo)) base).mpr rfl

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
