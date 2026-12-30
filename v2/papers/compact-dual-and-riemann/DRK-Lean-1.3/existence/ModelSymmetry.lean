import ModelOrbits

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
open Seed Direction Generation

/-! ## NativeTableResponseBase -/
section
open NativeIncidencePlane (Radial)
open AreaLaw
variable {X : Type} {Q : X → X → Prop}
variable {x y t : X}

def Silent (Q : X → X → Prop) (x y : X) :=
  ∀ t, Radial Q y t → ¬ Q x t

end

/-! ## NativeTableResponseLine -/
section
open NativeIncidencePlane (Radial Times)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o x y a k : X}
variable (p : Spine Q e f o)
include p

theorem line_pair (rx : Radial Q e x) (adj : Adjoint Q e f y k) (xk : Times Q e f x k a) :
    Projective.pairing Q e x y a :=
  pair_grid p (p.row_zero rx) (p.row_zero adj.radial) adj (adjoint_zero p) xk
    (p.times_zero_right (zero_axis p.origin))
    ((Seed.moves p.incidence p.moves).plus_zero (product_axis xk) p.origin)

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction

/-! ## NativeStateSymmetryPhase -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation
open NativeIncidencePlane (Origin Radial Times)
open AreaLaw
open PencilMoves (zero_axis)
open PencilMoves (product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f g k x y z w o a b c r s t u v : X}
variable {h : X}
variable {M : X → X → Prop}

theorem axial_norm (p : Spine Q e f o) (h : Anchor Q e)
    (ra : Radial Q e a) (ha : Anchor Q a) (ak : Adjoint Q e f a k) :
    Times Q e f a k e := by
  obtain ⟨u,b,hu,rb,sum,hit⟩ := ha
  obtain rfl := p.pin hu
  have na : ¬ Origin Q a := fun t => t b (p.symmetric hit)
  have be := (p.pencil ra na _).mp rb
  have add := (p.incidence.projective_plus p.moves b a u).mp ⟨be,ra,zero_axis hu,sum⟩
  obtain ⟨v,bk⟩ := p.product be ak.1
  obtain ⟨w,aw⟩ := p.product ra ak.1
  have ev := (pair_hit p (line_pair p be ak bk)).mp hit
  obtain ⟨s,hs,opp⟩ := (anchor_edge p.incidence p.moves h (product_axis bk)).mp ev
  have z := p.right_dist add bk aw (p.times_zero_left ak.1)
  have ops := Seed.moves p.incidence p.moves
  have we := ops.cancel hu z (ops.commute hu (p.pin hs ▸ opp))
  exact we ▸ aw

theorem phase (p : Spine Q e f o) (h : Anchor Q e) (c : Abelian Q e f)
    (ra : Radial Q e a) (ha : Anchor Q a) :
    ∃ M, Bridge Q Q M ∧ Generation.Parallel Q M ∧ M o o ∧ M e a ∧
      ∀ x y u v, M x u → M y v → ∀ t,
        Projective.pairing Q e x y t ↔ Projective.pairing Q e u v t := by
  obtain ⟨k,ak⟩ := adjoint_exists p ra
  have norm := axial_norm p h ra ha ak
  have na : ¬ Origin Q a := by
    obtain ⟨_,_,_,_,_,t⟩ := ha
    exact fun r => r _ (p.symmetric t)
  obtain ⟨M,m,mo,ma⟩ := p.normalize ra na
  have go {x y u v t : X} (xu : M x u) (yv : M y v) (g : Projective.pairing Q e x y t) :
      Projective.pairing Q e u v t := by
    obtain ⟨r,prod⟩ := p.product ra g.1
    exact pair_move p m m mo mo ma ma ak xu yv g prod
      (p.associate (c prod) norm (p.unit_right g.1))
  refine ⟨M,⟨m.total,m.onto,?_⟩,m,mo,ma,?_⟩
  · intro x y u v xu yv
    obtain ⟨_,_,g,_⟩ := pair_value p x y
    exact (pair_hit p g).trans (pair_hit p (go xu yv g)).symm
  intro x y u v xu yv t
  refine ⟨go xu yv,?_⟩
  intro b
  obtain ⟨r,_,g,_⟩ := pair_value p x y
  exact pair_unique p (go xu yv g) b ▸ g

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

/-! ## NativeTableResponseLinear -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
open NativeIncidencePlane (Plus Times)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b a' b' r s : X}

theorem opposite_factors (p : Spine Q e f o) (ga : Plus Q e f a a' o)
    (gb : Plus Q e f b b' o) (ab : Times Q e f a b r) (ab' : Times Q e f a' b' s) : r=s := by
  have m := Seed.moves p.incidence p.moves
  have ra := (product_axes ab).1
  have rb := (product_axes ab').2
  obtain ⟨_,t⟩ := p.product ra rb
  exact m.cancel p.origin (m.commute p.origin (p.left_dist gb ab t (p.times_zero_right ra)))
    (p.right_dist ga t ab' (p.times_zero_left rb))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction

/-! ## ReturnScalarNormalize -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation AreaLaw
open NativeIncidencePlane (Plus Times)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a i j x y z : X}
open OrbitTest
open Temperature

theorem cx_negative_mul (p : Spine Q e f o) (xi : Plus Q e f x i o)
    (yj : Plus Q e f y j o) (xy : Times Q e f x y z) : Times Q e f i j z := by
  have ri := ((p.incidence.projective_plus p.moves _ _ _).mpr xi).2.1
  have rj := ((p.incidence.projective_plus p.moves _ _ _).mpr yj).2.1
  obtain ⟨a,ij⟩ := p.product ri rj
  exact (opposite_factors p xi yj xy ij).symm ▸ ij

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation

/-! ## NativeStateSymmetryNegate -/
section
open NativeIncidencePlane (Same Grid Plus Times)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f j k x y z w o a b c r s t u v l : X}
variable {a' b' d : X}
variable (p : Spine Q e f o)
include p

theorem negate_reverse (s : IntrinsicSum Q x y o) : IntrinsicSum Q y x o := by
  obtain ⟨_,_,_,_,_,_,gx,gy,t,u,go⟩ := (p.incidence.intrinsic_sum p.moves _ _ _).mpr s
  have ops := Seed.moves p.incidence p.moves
  exact (p.incidence.intrinsic_sum p.moves _ _ _).mp
    ⟨_,_,_,_,_,_,gy,gx,ops.commute p.origin t,ops.commute p.origin u,go⟩

theorem negate_coords (gx : Grid Q e f a b x) (gy : Grid Q e f c d y)
    (s : IntrinsicSum Q x y o) : Plus Q e f a c o ∧ Plus Q e f b d o := by
  obtain ⟨_,h,t⟩ := s
  exact p.incidence.sum_coords p.moves h gx gy (p.row_zero (zero_axis p.origin)) t

theorem negate_factors (ac : Plus Q e f a a' o) (bd : Plus Q e f b b' o)
    (j : Adjoint Q e f b c) (k : Adjoint Q e f b' d)
    (m : Times Q e f a c t) (n : Times Q e f a' d u) : t = u := by
  obtain ⟨_,hz,op⟩ := j.negative p k ⟨o,p.origin,bd⟩
  exact opposite_factors p ac (p.pin hz ▸ op) m n

theorem negate_pairing (s : IntrinsicSum Q x u o) (t : IntrinsicSum Q y v o) (z : X) :
    Projective.pairing Q e x y z ↔ Projective.pairing Q e u v z := by
  obtain ⟨_,_,gx⟩ := p.cover x
  obtain ⟨_,_,gy⟩ := p.cover y
  obtain ⟨_,_,gu⟩ := p.cover u
  obtain ⟨_,_,gv⟩ := p.cover v
  obtain ⟨sx,sy⟩ := negate_coords p gx gu s
  obtain ⟨tx,ty⟩ := negate_coords p gy gv t
  obtain ⟨_,j⟩ := adjoint_exists p gy.1
  obtain ⟨_,k⟩ := adjoint_exists p gy.2.1
  obtain ⟨_,l⟩ := adjoint_exists p gv.1
  obtain ⟨_,h⟩ := adjoint_exists p gv.2.1
  obtain ⟨_,m⟩ := p.product gx.1 j.1
  obtain ⟨_,n⟩ := p.product gx.2.1 k.1
  obtain ⟨_,m'⟩ := p.product gu.1 l.1
  obtain ⟨_,n'⟩ := p.product gu.2.1 h.1
  obtain rfl := negate_factors p sx tx j l m m'
  obtain rfl := negate_factors p sy ty k h n n'
  obtain ⟨_,sum⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin
    (product_axis m) (product_axis n)
  have left := pair_grid p gx gy j k m n sum
  have right := pair_grid p gu gv l h m' n' sum
  exact ⟨fun a => pair_unique p left a ▸ right,fun b => pair_unique p right b ▸ left⟩

theorem negate_bridge : Bridge Q Q (fun x y => IntrinsicSum Q x y o) := by
  have total (x : X) : ∃ y, IntrinsicSum Q x y o :=
    ((p.incidence.point_sum p.moves).onto x o).imp
      fun _ => (p.incidence.intrinsic_sum p.moves _ _ _).mp
  refine ⟨total,fun y => (total y).imp fun _ => negate_reverse p,?_⟩
  intro x y u v s t
  obtain ⟨_,_,a,_⟩ := pair_value p x y
  exact (pair_hit p a).trans (pair_hit p ((negate_pairing p s t _).mp a)).symm

theorem negate_square (x z : X) :
    (∃ y, IntrinsicSum Q x y o ∧ IntrinsicSum Q y z o) ↔ SameRow Q x z := by
  obtain ⟨_,_,gx⟩ := p.cover x
  obtain ⟨_,_,gz⟩ := p.cover z
  constructor
  · rintro ⟨y,s,t⟩
    obtain ⟨_,_,gy⟩ := p.cover y
    obtain ⟨a,b⟩ := negate_coords p gy gx (negate_reverse p s)
    obtain ⟨c,d⟩ := negate_coords p gy gz t
    have ops := Seed.moves p.incidence p.moves
    obtain rfl := ops.cancel p.origin a c
    obtain rfl := ops.cancel p.origin b d
    exact p.labels gx gz
  · intro rows
    obtain ⟨rfl,rfl⟩ := p.incidence.coords p.moves gx gz rows
    obtain ⟨y,s⟩ := (negate_bridge p).left x
    obtain ⟨_,_,gy⟩ := p.cover y
    obtain ⟨a,b⟩ := negate_coords p gy gx (negate_reverse p s)
    exact ⟨y,s,(p.incidence.intrinsic_sum p.moves _ _ _).mp
      ⟨_,_,_,_,_,_,gy,gz,a,b,p.row_zero (zero_axis p.origin)⟩⟩

theorem negate_parallel : Generation.Parallel Q (fun x y => IntrinsicSum Q x y o) := by
  have d := negate_bridge p
  refine ⟨d.left,d.right,?_⟩
  intro k x y u v nk s t
  have r := p.incidence.point_sum p.moves
  have sub {a b c d : X} (h : IntrinsicSum Q a c o) (l : IntrinsicSum Q b d o)
      (eq : Same Q k a b) : Same Q k c d := by
    obtain ⟨_,w⟩ := r.total a d
    have ac := (p.incidence.intrinsic_sum p.moves _ _ _).mpr h
    have bd := (p.incidence.intrinsic_sum p.moves _ _ _).mpr l
    exact r.back nk ac w (r.compatible nk (flip eq) ident bd w)
  exact ⟨sub s t,sub (negate_reverse p s) (negate_reverse p t)⟩

end

/-! ## NativeStateSymmetryOrbit -/
section
open NativeIncidencePlane (Origin Radial)
open AreaLaw
variable {X : Type} {Q P : X → X → Prop}
variable {e f g j k x y z w o a b r s t u v : X}
variable {n h : X}
variable {M D : X → X → Prop}

def Normal (Q : X → X → Prop) (a : X) :=
  ∃ o b, Origin Q o ∧ IntrinsicSum Q b a o ∧ Q b a

theorem normal_image (d : Bridge Q P D) (m : D e g) (h : Normal Q e) : Normal P g := by
  obtain ⟨o,b,r,t,k⟩ := h
  obtain ⟨u,w⟩ := d.left o
  obtain ⟨v,bv⟩ := d.left b
  exact ⟨_,_,(d.origin w).mp r,push_sum d bv m w t,(d.edge bv m).mp k⟩

theorem axial_normal (p : Spine Q e f o) (ra : Radial Q e a) (t : Normal Q a) :
    Anchor Q a := by
  obtain ⟨z,b,h,s,j⟩ := t
  obtain rfl := p.pin h
  have n : ¬ Origin Q a := fun h => h _ (p.symmetric j)
  have r : Radial Q e b := p.parallel_axis (M:=fun x y => IntrinsicSum Q x y z)
    (negate_parallel p) (p.bridge_pin (D:=fun x y => IntrinsicSum Q x y z) (negate_bridge p)) ra (negate_reverse p s)
  exact ⟨_,_,h,(p.pencil ra n _).mpr r,s,j⟩

end

/-! ## NativeCompletePair -/
section
open NativeIncidencePlane (Origin)
open AreaLaw
variable {X : Type} {Q : X → X → Prop}
variable {e f x o u : X}

theorem normal_live (p : Spine Q e f o) (u : Normal Q x) : ¬ Origin Q x := by
  obtain ⟨_,_,_,_,edge⟩ := u
  exact fun hx => hx _ (p.symmetric edge)

end

/-! ## NativeStateSymmetryTurn -/
section
open AreaLaw
open PencilMoves (zero_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f g j x y z w o a b r s t u v l : X}
variable {h : X}
variable {N D : X → X → Prop}
variable (p : Spine Q e f o)
include p

theorem negative_turn : Turn Q (fun x y => IntrinsicSum Q x y o) := by
  refine ⟨negate_parallel p,⟨o,p.origin,p.bridge_pin (D:=fun x y => IntrinsicSum Q x y o)
    (negate_bridge p)⟩,fun x _ z u v => (negate_square p x z).mp ⟨_,u,v⟩,?_⟩
  intro still
  obtain ⟨a,h⟩ := (negate_bridge p).left e
  have v := p.axis (.inl rfl) (x:=a) (fun y => (still e a h y).symm)
  subst a
  exact p.not_two ⟨o,p.origin,(p.incidence.projective_plus p.moves e e o).mp
    ⟨.inl rfl,.inl rfl,zero_axis p.origin,h⟩⟩

theorem turn_sum (h : Turn Q D) (v : D x y) : IntrinsicSum Q x y o := by
  obtain ⟨a,da⟩ := h.1.total e
  obtain ⟨z,hz,dz⟩ := h.2.1
  obtain ⟨w,s⟩ := (negate_bridge p).left x
  have neg := (p.incidence.projective_plus p.moves e a o).mpr (turn_value p h da)
  have eq := parallel_rows p (N:=fun x y => IntrinsicSum Q x y o) h.1
    (negate_parallel p) (p.pin hz ▸ dz)
    (p.bridge_pin (D:=fun x y => IntrinsicSum Q x y o) (negate_bridge p)) da neg.2.2.2 v s
  obtain ⟨_,_,gx⟩ := p.cover x
  obtain ⟨_,_,gy⟩ := p.cover y
  obtain ⟨_,_,gw⟩ := p.cover w
  obtain ⟨rfl,rfl⟩ := p.incidence.coords p.moves gy gw eq
  obtain ⟨l,r⟩ := negate_coords p gx gw s
  exact (p.incidence.intrinsic_sum p.moves _ _ _).mp
    ⟨_,_,_,_,_,_,gx,gy,l,r,p.row_zero (zero_axis p.origin)⟩

theorem contact_iff : ContactUnit Q a ↔ Normal Q a := by
  constructor
  · rintro ⟨_,b,t,j,h⟩
    exact ⟨o,b,p.origin,negate_reverse p (turn_sum p t j),p.symmetric h⟩
  · rintro ⟨_,b,g,l,r⟩
    exact ⟨_,b,negative_turn p,negate_reverse p (p.pin g ▸ l),p.symmetric r⟩

end

/-! ## NativeShearPin -/
section
open AreaLaw
variable {X : Type} {Q : X → X → Prop}
variable {e f o s : X}

theorem Start.from_contact (s : Start Q e f o) : Anchor Q e :=
  axial_normal s.1.spine (.inl rfl) ((contact_iff s.1.spine).mp s.2.2)

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

/-! ## ReturnSubplaneGrid -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation AreaLaw
open NativeIncidencePlane (Radial Plus)
variable {X : Type} {Q : X → X → Prop}
variable {e f o l z w : X}
open OrbitTest
open Temperature
variable {s : X}

theorem gp_grid_contact (s : Start Q e f o) (l : Radial Q e z) :
    Q e z ↔ Plus Q e f e z o := by
  have p := s.1.spine
  apply (anchor_edge p.incidence p.moves s.from_contact l).trans
  constructor
  · rintro ⟨w,zero,op⟩
    exact p.pin zero ▸ op
  exact fun op => ⟨o,p.origin,op⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

/-! ## NativeTableResponseProbes -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
open Seed Direction Generation
variable {X : Type} {Q : X → X → Prop}
variable {e f o x y z w t : X}
variable {a b u v : X} {D : X → X → Prop}

theorem probe_at (g : Projective.pairing Q e x y a) (d : Dilation Q D) (dt : D e t) :
    ProbeHit Q D x y ↔ Q a t := by
  have test {w} (dw : D y w) := g.2 t w ⟨d.ray dt,D,w,d,dt,dw,fun _ => Iff.rfl⟩
  refine ⟨fun ⟨_,dw,hit⟩ => (test dw).mpr hit,fun hit => ?_⟩
  obtain ⟨_,dw⟩ := d.total y
  exact ⟨_,dw,(test dw).mp hit⟩

variable (p : Spine Q e f o)
include p

theorem probe_equal (g : Projective.pairing Q e x y a) (j : Projective.pairing Q e u v b) :
    SameProbes Q x y u v ↔ a=b := by
  constructor
  · intro same
    apply p.axis_unique g.1 j.1
    intro t rt
    obtain ⟨D,d,dt⟩ := p.moves.dilations t rt
    exact (probe_at g d dt).symm.trans ((same D d).trans (probe_at j d dt))
  · rintro rfl D d
    obtain ⟨_,dt⟩ := d.total e
    exact (probe_at g d dt).trans (probe_at j d dt).symm

theorem probe_pair (same : SameProbes Q x y u v) (z : X) :
    Projective.pairing Q e x y z ↔ Projective.pairing Q e u v z := by
  obtain ⟨_,_,g,t⟩ := pair_value p x y
  obtain ⟨_,_,j,r⟩ := pair_value p u v
  obtain rfl := (probe_equal p g j).mp same
  exact ⟨fun h => (t z h).symm ▸ j,fun h => (r z h).symm ▸ g⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction

/-! ## NativeProjectiveBalanceRight -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance
open Seed Direction Generation
open NativeIncidencePlane (Radial)
open PencilMoves (zero_axis)
variable {X : Type} {Q : X → X → Prop} {e f o : X}

theorem right_axes (p : Spine Q e f o) :
    Projective.pairing Q e e f o ∧
      ∀ z, Projective.pairing Q e e e z ↔ Projective.pairing Q e f f z := by
  have m := Seed.moves p.incidence p.moves
  have re : Radial Q e e := .inl rfl
  have ro := zero_axis (e:=e) p.origin
  have gf := p.incidence.mark p.origin
  have ff := pair_grid p gf gf (adjoint_zero p) (adjoint_unit p)
    (p.times_zero_left ro) (p.unit_left re) (m.commute p.origin (m.plus_zero re p.origin))
  exact ⟨pair_grid p (p.row_zero re) gf (adjoint_zero p) (adjoint_unit p)
    (p.times_zero_right re) (p.times_zero_left re) (m.plus_zero ro p.origin),
    probe_pair p ((probe_equal p (p.unit_pair re) ff).mpr rfl)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance

/-! ## NativeShearFollow -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation
open AreaLaw
variable {X : Type} {Q : X → X → Prop}
variable {e f x y w o a r u v : X}
variable (p : Spine Q e f o)
include p

theorem deflect_iff : Deflect Q e x y w u ↔
    ∃ a v, Projective.pairing Q e w y a ∧ ProjectiveScale Q e a x v ∧ IntrinsicSum Q w v u := by
  refine ⟨?_,?_⟩
  · rintro ⟨_,_,pro,sc,add⟩
    exact ⟨_,_,(probe_pair p pro _).mpr (p.unit_pair sc.1),sc,add⟩
  rintro ⟨_,_,r,sc,add⟩
  exact ⟨_,_,(probe_equal p r (p.unit_pair r.1)).mpr rfl,sc,add⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

/-! ## NativeTableResponseSilent -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
open Seed Direction
open NativeIncidencePlane (Origin Radial)
open PencilMoves (zero_axis)
variable {X : Type} {Q S : X → X → Prop} {e f o x y r t : X}

theorem silent_bridge (m : Bridge Q Q S) (u : S x r) (v : S y t)
    (h : Silent Q x y) : Silent Q r t := by
  intro w rw hit
  obtain ⟨_,d,_,g⟩ := m.flip.ray v rw
  exact h _ g ((m.edge u d).mpr hit)

theorem silent_pair (p : Spine Q e f o) (h : Silent Q x y) :
    Projective.pairing Q e x y o := by
  refine ⟨zero_axis p.origin,?_⟩
  rintro s v ⟨_,_,_,d,_,yw,row⟩
  exact ⟨fun hit => (p.origin s hit).elim,fun hit =>
    (h _ (d.ray yw) (p.symmetric ((row x).mpr (p.symmetric hit)))).elim⟩

theorem radial_scale (p : Spine Q e f o) (ny : ¬ Origin Q y) (rt : Radial Q y t) :
    ∃ s, ProjectiveScale Q e s y t := by
  obtain ⟨S,a,m,ya,ra⟩ := p.orbits.transitive y
  have na : ¬ Origin Q a := fun h => ny ((m.origin ya).mpr h)
  obtain ⟨b,tb,_,ab⟩ := m.ray ya rt
  obtain ⟨z,rz,za,_⟩ := p.divide_right ra na ((p.pencil ra na _).mp ab)
  obtain ⟨D,d,de⟩ := p.moves.dilations z rz
  obtain ⟨_,da⟩ := d.total a
  have dab : D a b := p.incidence.rays.single (p.incidence.product p.moves d de ra da) za ▸ da
  let T := fun u v => Radial Q u v ∧ ∃ i j, S u i ∧ D i j ∧ S v j
  have lift : Dilation Q T := by
    refine ⟨?_,fun h => h.1,?_⟩
    · intro u
      obtain ⟨i,ui⟩ := m.left u
      obtain ⟨_,ij⟩ := d.total i
      obtain ⟨_,vj,_,uv⟩ := m.flip.ray ui (d.ray ij)
      exact ⟨_,uv,_,_,ui,ij,vj⟩
    · rintro k u v w z nk same ⟨_,_,_,ui,ij,wj⟩ ⟨_,_,_,vl,ln,zn⟩
      obtain ⟨_,kg⟩ := m.left k
      exact m.flip.same kg wj zn (d.compatible (fun g => nk ((m.origin kg).mpr g))
        (m.same kg ui vl same) ij ln)
  obtain ⟨_,es⟩ := lift.total e
  exact ⟨_,lift.ray es,T,t,lift,es,⟨rt,a,b,ya,dab,tb⟩,fun _ => Iff.rfl⟩

theorem silent_iff (p : Spine Q e f o) (ny : ¬ Origin Q y) :
    Silent Q x y ↔ Projective.pairing Q e x y o := by
  refine ⟨silent_pair p,?_⟩
  intro g t rt hit
  obtain ⟨s,d⟩ := radial_scale p ny rt
  exact p.origin s ((g.2 s t d).mpr hit)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction

/-! ## RayTransport -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RayCycle
open Seed Direction Generation AreaLaw
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin)
variable {X : Type} {e f o : X}
open OrbitTest
variable {Q : X → X → Prop} {a b t w x y : X}
variable {q : X}

theorem along_scale (p : Spine Q e f o) (nx : ¬ Origin Q x) (a : Aligned Q x y) :
    ∃ b, ProjectiveScale Q e b x y := by
  obtain ⟨_,rad,row⟩ := a
  obtain ⟨b,rb,_,w,m,me,t,rw⟩ := radial_scale p nx rad
  exact ⟨b,rb,_,w,m,me,t,fun q => (rw q).trans (row q)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RayCycle

/-! ## ReturnProjectivitySpan -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation AreaLaw
open NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b h m y w u t : X}
open OrbitTest
open RayCycle Temperature
open NativeIncidencePlane (Same)
variable {g : X}

/-- Moving a live direction onto the first axis and pulling the second
    axis back produces a probe whose zero class is that direction. -/
theorem pj_annihilator (p : Spine Q e f o) (ny : ¬ Origin Q y) :
    ∃ w, Projective.pairing Q e y w o ∧
      ∀ u, Projective.pairing Q e u w o → Aligned Q y u := by
  obtain ⟨_,a,m,ya,ra⟩ := p.orbits.transitive y
  obtain ⟨w,wf⟩ := m.right f
  obtain ⟨_,g,ef,_⟩ := p.exchange
  have nw : ¬ Origin Q w := fun hw => p.unit ((g.origin ef).mpr ((m.origin wf).mp hw))
  have na : ¬ Origin Q a := fun ha => ny ((m.origin ya).mpr ha)
  have hit := m.flip.same wf (p.bridge_pin m.flip) ya ((p.low a).mp ra)
  refine ⟨w,silent_pair p (fun t rt h => p.origin _ ((hit t rt).mpr h)),?_⟩
  intro u uw
  have quiet := (silent_iff p nw).mpr uw
  have row : Same Q w o u :=
    fun t rt => ⟨fun h => (p.origin t h).elim,fun h => (quiet t rt h).elim⟩
  obtain ⟨b,ub⟩ := m.left u
  have rb := (p.low b).mpr (m.same wf (p.bridge_pin m) ub row)
  exact four_aligned m.flip ya ub ⟨_,(p.pencil ra na b).mpr rb,fun _ => Iff.rfl⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation

/-! ## NativeAntipodePerp -/
section
open NativeIncidencePlane (Origin)
open AreaLaw
variable {X : Type} {Q : X → X → Prop}
variable {e f x y o u t : X}
variable {n : X}

theorem diagonal_null (p : Spine Q e f o) (k : Projective.pairing Q e x x o) : Origin Q x := by
  intro t h
  have n : ¬ Origin Q x := fun b => b _ h
  exact p.own_probe n (fun u r => ⟨fun l => (p.origin u l).elim,
    fun l => ((silent_iff p n).mpr k u r l).elim⟩)

theorem square_zero_flip (p : Spine Q e f o) (k : Projective.pairing Q e x y o) :
    Projective.pairing Q e y x o := by
  obtain ⟨_,_,t,_⟩ := pair_value p y x
  exact adjoint_unique p (pair_hermitian p k t) (adjoint_zero p) ▸ t

end

/-! ## NativeTotalProduct -/
section
open NativeIncidencePlane (Radial)
open AreaLaw
variable {X : Type}
variable {e x y z t u : X}
variable {K : X → X → X → Prop}
variable {M N : X → X → Prop}

def SymmetryPairing (K : X → X → X → Prop) (e x y z : X) :=
  Radial (Links K) e z ∧ ∀ M N t u, LinkedPair K M N → M e t → M y u →
    (Links K x u ↔ Links K z t)

end

/-! ## NativeTotalCompare -/
section
open AreaLaw
variable {X : Type}
variable {e x a : X}
variable {K : X → X → X → Prop}

def Address (K : X → X → X → Prop) (e x : X) := ∃ a, SymmetryPairing K e x e a

end

/-! ## NativeTotalTransfer -/
section
variable {X : Type} {M N D U V : X → X → Prop} {K : X → X → X → Prop}
variable {e a b x y : X}

theorem total_on_axis (m : LinkedPair K M N) (ea : M e a) (v : Aligned (Links K) a b) :
    Aligned (Links K) e b :=
  total_aligned_flip ((m.1.2.2 ea b).mpr (total_aligned_flip v))

theorem linked_reverse (m : LinkedPair K M N) : LinkedPair K (Reverse M) (Reverse N) := by
  have back {T} (g : LineMotion (Links K) T) : LineMotion (Links K) (Reverse T) :=
    ⟨g.2.1,g.1,fun h k => (g.2.2 h k).symm⟩
  exact ⟨back m.1,back m.2.1,fun r s z => ⟨(m.2.2 r s z).1.symm,(m.2.2 r s z).2.symm⟩⟩

theorem linked_join (m : LinkedPair K M N) (n : LinkedPair K U V) :
    LinkedPair K (Chain M U) (Chain N V) := by
  have join {T S} (h : LineMotion (Links K) T) (g : LineMotion (Links K) S) :
      LineMotion (Links K) (Chain T S) := by
    refine ⟨?_,?_,fun ⟨_,r,s⟩ k => (h.2.2 r k).trans (g.2.2 s k)⟩
    · intro x
      obtain ⟨a,r⟩ := h.1 x
      obtain ⟨_,s⟩ := g.1 a
      exact ⟨_,_,r,s⟩
    intro y
    obtain ⟨a,s⟩ := g.2.1 y
    obtain ⟨_,r⟩ := h.2.1 a
    exact ⟨_,_,r,s⟩
  refine ⟨join m.1 n.1,join m.2.1 n.2.1,?_⟩
  rintro _ _ _ _ ⟨_,r,u⟩ ⟨_,s,v⟩ z
  exact ⟨(m.2.2 r s z).1.trans (n.2.2 u v z).1,(m.2.2 r s z).2.trans (n.2.2 u v z).2⟩

theorem linked_transfer (t : Transport K D) (m : LinkedPair K M N) :
    LinkedPair K (Transported (Reverse D) M) (Transported (Reverse D) N) := by
  have b := Transport.links t
  have carry {T} (h : LineMotion (Links K) T) :
      LineMotion (Links K) (Transported (Reverse D) T) := by
    refine ⟨?_,?_,?_⟩
    · intro x
      obtain ⟨a,u⟩ := t.1 x
      obtain ⟨b,w⟩ := h.1 a
      obtain ⟨_,v⟩ := t.2.1 b
      exact ⟨_,a,b,u,w,v⟩
    · intro y
      obtain ⟨b,v⟩ := t.1 y
      obtain ⟨a,w⟩ := h.2.1 b
      obtain ⟨_,u⟩ := t.2.1 a
      exact ⟨_,a,b,u,w,v⟩
    rintro _ _ ⟨_,_,u,w,v⟩ k
    obtain ⟨j,kj⟩ := t.1 k
    exact ⟨fun z => four_aligned b.flip kj v
      ((h.2.2 w j).mp (four_aligned b kj u z)),
      fun z => four_aligned b.flip kj u ((h.2.2 w j).mpr (four_aligned b kj v z))⟩
  refine ⟨carry m.1,carry m.2.1,?_⟩
  rintro _ _ _ _ ⟨_,_,dx,r,du⟩ ⟨_,_,dy,s,dv⟩ z
  exact ⟨(t.2.2 dx dy z).trans ((m.2.2 r s z).1.trans (t.2.2 du dv z).symm),
    (t.2.2 dy dx z).trans ((m.2.2 r s z).2.trans (t.2.2 dv du z).symm)⟩

theorem total_orbit_transfer (t : Transport K D) (xv : D x a) (yv : D y b)
    (r : ∃ M N, LinkedPair K M N ∧ M e a) (s : ∃ M N, LinkedPair K M N ∧ M e b) :
    ∃ M N, LinkedPair K M N ∧ M x y := by
  obtain ⟨_,_,m,ea⟩ := r
  obtain ⟨_,_,n,eb⟩ := s
  exact ⟨_,_,linked_transfer t (linked_join (linked_reverse m) n),a,b,xv,⟨e,ea,eb⟩,yv⟩

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

/-! ## NativeTranslationGap -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation
open NativeIncidencePlane (Origin)
open AreaLaw
open NativeIncidencePlane (Same)
variable {X : Type} {Q : X → X → Prop}
variable {e f g i k x y o a b r s t v : X}
variable {M : X → X → Prop}

def Gap (Q : X → X → Prop) (f o : X) :=
  ∃ x, ¬ Origin Q x ∧ Same Q f o x

namespace MotionCore
variable (d : MotionCore Q e f o)
include d

theorem quiet_image (h : Quiet Q f o x) : ImagePoint Q e o x := by
  obtain ⟨_,i,_,k⟩ := d.read x
  exact (k _ h ident).symm ▸ i

theorem quiet_unique (a : Quiet Q f o x) (b : Quiet Q f o y)
    (s : Same Q e x y) : x=y := by
  obtain ⟨_,_,_,k⟩ := d.read y
  exact (k x a s).trans (k y b ident).symm

theorem quiet_low (h : Same Q f o x) : Quiet Q f o x :=
  fun t r _ v => d.origin _ ((h t r).mpr v)

theorem pin_origin (hx : Origin Q x) : x=o :=
  d.quiet_unique (fun _ _ _ => hx _) (fun _ _ _ => d.origin _)
    (fun _ _ => ⟨fun g => (hx _ g).elim,fun g => (d.origin _ g).elim⟩)

theorem bridge_origin (m : Bridge Q Q M) : M o o := by
  obtain ⟨_,h⟩ := m.left o
  exact d.pin_origin ((m.origin h).mp d.origin) ▸ h

theorem gap_unit (g : Gap Q f o) : ¬ Origin Q e := by
  obtain ⟨x,nx,_⟩ := g
  exact fun he => nx (fun y v => d.active ⟨x,y,v⟩ he)

theorem gap_high (g : Gap Q f o) : ¬ Origin Q f := by
  obtain ⟨_,m,h,_⟩ := d.exchange
  exact fun hf => d.gap_unit g ((m.origin h).mpr hf)

theorem gap_axis (g : Gap Q f o) : Same Q f o e := by
  have nf := d.gap_high g
  obtain ⟨_,nx,h⟩ := g
  rcases d.quiet_image (d.quiet_low h) with rfl|⟨_,m,mo,me⟩
  · exact (nx d.origin).elim
  exact (m.compare nf mo me).mpr h

theorem gap_low (g : Gap Q f o) (x : X) : ImagePoint Q e o x ↔ Same Q f o x := by
  refine ⟨?_,fun h => d.quiet_image (d.quiet_low h)⟩
  rintro (rfl|⟨_,m,mo,mx⟩)
  · exact ident
  exact (m.compare (d.gap_high g) mo mx).mp (d.gap_axis g)

theorem gap_quiet (g : Gap Q f o) (x : X) : ImagePoint Q e o x ↔ Quiet Q f o x :=
  ⟨fun h => d.quiet_low ((d.gap_low g x).mp h),d.quiet_image⟩

theorem gap_unique (g : Gap Q f o) (ix : ImagePoint Q e o x) (iy : ImagePoint Q e o y)
    (s : Same Q e x y) : x=y :=
  d.quiet_unique ((d.gap_quiet g x).mp ix) ((d.gap_quiet g y).mp iy) s

end MotionCore

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation

/-! ## NativeTranslationGroup -/
section
open NativeIncidencePlane (Origin)
open AreaLaw
open NativeIncidencePlane (Same)
variable {X : Type} {Q : X → X → Prop}
variable {e f g k x y z w o a b c r s t u v l : X}
variable {U : X → X → Prop} {q : X}
variable {A : X → X → X → Prop}
variable {M : X → X → Prop}

structure SumLaws (Q : X → X → Prop) (o : X) : Prop where
  origin : Origin Q o
  slides : Generation.Slides Q
  four : Four Q
  reversible : Reversible Q (IntrinsicSum Q)
  single : ∀ {x y z w}, IntrinsicSum Q x y z → IntrinsicSum Q x y w → SameRow Q z w
  assoc : ∀ {x y z a b u v}, IntrinsicSum Q x y a → IntrinsicSum Q y z b →
    IntrinsicSum Q a z u → IntrinsicSum Q x b v → SameRow Q u v
  comm : ∀ {x y u v}, IntrinsicSum Q x y u → IntrinsicSum Q y x v → SameRow Q u v
  cancel : ∀ {x y z u v}, IntrinsicSum Q x y u → IntrinsicSum Q x z v →
    SameRow Q u v → SameRow Q y z
  inverse : ∀ x, ∃ y, IntrinsicSum Q x y o ∧ IntrinsicSum Q y x o
  slide : ∀ {x k}, ¬ Origin Q k → Same Q k o x → ∃ M, Slide Q k M ∧ M o x
  agreement : ∀ {T U : X → X → X → Prop} {x y z w},
    ProbeSum Q T → ProbeSum Q U → T x y z → U x y w → SameRow Q z w
  common_inverse : ∀ x, ∃ y, ∀ {T : X → X → X → Prop}, ProbeSum Q T → T x y o ∧ T y x o

theorem sum_laws (p : Spine Q e f o) : SumLaws Q o := by
  have ho : ∃ v, Origin Q v := ⟨o,p.origin⟩
  have rev := Generation.intrinsic_reversible ho p.slides p.four
  have pin {z : X} (s : SameRow Q o z) : z = o :=
    p.pin (fun k h => p.origin k ((s k).mpr h))
  have both (x : X) : ∃ y, IntrinsicSum Q x y o ∧ IntrinsicSum Q y x o := by
    obtain ⟨y,v⟩ := rev.onto x o
    obtain ⟨z,w⟩ := rev.total y x
    have eq := pin (four_comm p.four p.origin rev.toProbeSum v w)
    exact ⟨y,v,eq ▸ w⟩
  have at_origin {T : X → X → X → Prop} {x y : X} (t : ProbeSum Q T)
      (v : IntrinsicSum Q x y o) : T x y o := by
    obtain ⟨z,w⟩ := t.total x y
    exact pin (Generation.intrinsic_single ho p.four v ⟨_,t,w⟩) ▸ w
  refine ⟨p.origin,p.slides,p.four,rev,fun s t => Generation.intrinsic_single ho p.four s t,
    fun a b u v => four_assoc p.four p.origin rev.toProbeSum a b u v,
    fun s t => four_comm p.four p.origin rev.toProbeSum s t,?_,both,?_,
    fun h g s t => Generation.sum_rows ho p.four h g s t,?_⟩
  · intro x y z u v l r eq k
    have back (nk : ¬ Origin Q k) : Q y k ↔ Q z k :=
      rev.back nk l r (fun w _ => eq w) k (Or.inl rfl)
    exact ⟨fun h => (back (fun o => o y (p.symmetric h))).mp h,
      fun h => (back (fun o => o z (p.symmetric h))).mpr h⟩
  · intro x k nk s
    obtain ⟨_,u,_⟩ := both x
    exact four_slide p.four p.origin u nk s
  intro x
  obtain ⟨y,u,v⟩ := both x
  exact ⟨y,fun t => ⟨at_origin t u,at_origin t v⟩⟩

theorem SumLaws.read (s : SumLaws Q o) (h : ProbeSum Q A) :
    IntrinsicSum Q x y z ↔ ∃ w, A x y w ∧ SameRow Q w z := by
  constructor
  · intro v
    obtain ⟨w,t⟩ := h.total x y
    exact ⟨w,t,s.single ⟨_,h,t⟩ v⟩
  intro v
  refine ⟨fun a b c => ∃ u, A a b u ∧ SameRow Q u c,⟨?_,?_,?_⟩,v⟩
  · intro a b
    obtain ⟨u,t⟩ := h.total a b
    exact ⟨u,u,t,fun _ => Iff.rfl⟩
  · intro a ha b
    exact ⟨⟨b,(h.zero ha b).1,fun _ => Iff.rfl⟩,⟨b,(h.zero ha b).2,fun _ => Iff.rfl⟩⟩
  rintro k _ _ _ _ _ _ nk l r ⟨_,p,ru⟩ ⟨_,q,rv⟩
  exact link (fun t _ => (ru t).symm) (link (h.compatible nk l r p q) (fun t _ => rv t))

end

/-! ## NativeHomogeneousPanel -/
section
open NativeIncidenceDiagram (Area)
open NativeIncidencePlane (Radial Grid Times)
open AreaLaw
open PencilMoves (zero_axis)
open PencilMoves (product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f g x y z w o a b c r t u v l d : X}
variable {S : X → X → Prop}

theorem ShearPath.area (p : Spine Q e f o) (comm : Abelian Q e f)
    (path : ShearPath Q e x y u v) (g : Area Q e f x y z) : Area Q e f u v z := by
  have flat (w : X) : Area Q e f w w o := by
    obtain ⟨_,_,grid⟩ := p.cover w
    obtain ⟨_,ab⟩ := p.product grid.1 grid.2.1
    exact ⟨_,_,_,_,_,_,grid,grid,ab,comm ab,
      (Seed.moves p.incidence p.moves).plus_zero (product_axis ab) p.origin⟩
  exact path (fun a b => Area Q e f a b z)
    ⟨fun col r => area_shear_first p comm r col,
     fun col r => area_shear_second p comm r col,
     fun {a b} r => area_single p (flat a) r ▸ flat b⟩ g

theorem panel_sound (p : Spine Q e f o) (comm : Abelian Q e f)
    (step : PanelMove Q e f o a b c d) (ab : Times Q e f a b z) : Times Q e f c d z := by
  obtain ⟨_,_,_,_,gx,gy,gu,gv,path⟩ := step
  have ops := Seed.moves p.incidence p.moves
  have ar := (area_by_columns p gx gy ab (p.times_zero_left (zero_axis p.origin)) z).mpr
    (ops.commute p.origin (ops.plus_zero (product_axis ab) p.origin))
  exact (area_product_iff p _ _ _).mp ⟨_,_,_,p.origin,gu,gv,path.area p comm ar⟩

theorem panel_zero_column (p : Spine Q e f o) (x : X) : AlongColumn Q e o x x := by
  obtain ⟨_,_,g⟩ := p.cover x
  exact ⟨e,x,(p.incidence.projective_scale p.moves _ _ _).mpr
    ⟨.inl rfl,_,_,_,_,g,p.unit_left g.1,p.unit_left g.2.1,g⟩,
    ((sum_laws p).reversible.zero p.origin x).1⟩

theorem shear_collapsed (p : Spine Q e f o)
    (l : x=o ∨ y=o) (r : u=o ∨ v=o) : ShearPath Q e x y u v := by
  intro S h g
  have diag : ∀ w, S w w := by
    intro w
    rcases l with rfl|rfl
    · exact h.flat (h.left (panel_zero_column p y) g)
    exact h.flat (h.right (panel_zero_column p x) g)
  rcases r with rfl|rfl
  · exact h.left (column_reverse p (panel_zero_column p v)) (diag v)
  exact h.right (column_reverse p (panel_zero_column p u)) (diag u)

theorem panel_flat (p : Spine Q e f o) (ra : Radial Q e a) (rb : Radial Q e b)
    (rc : Radial Q e c) (rd : Radial Q e d) (l : a=o ∨ b=o) (r : c=o ∨ d=o) :
    PanelMove Q e f o a b c d := by
  obtain ⟨y,gy⟩ := p.incidence.make p.moves (zero_axis p.origin) rb
  obtain ⟨v,gv⟩ := p.incidence.make p.moves (zero_axis p.origin) rd
  have zero {t w : X} (g : Grid Q e f o t w) (ht : t=o) : w=o :=
    p.incidence.strip _ _ _ p.origin (ht ▸ g)
  exact ⟨a,y,c,v,p.row_zero ra,gy,p.row_zero rc,gv,
    shear_collapsed p (l.imp_right (zero gy)) (r.imp_right (zero gv))⟩

end

/-! ## NativeHomogeneousFold -/
section
open NativeIncidencePlane (Times)
open AreaLaw
open PencilMoves (product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f z o a b : X}

theorem panel_left (p : Spine Q e f o) (ba : Times Q e f b a z) :
    PanelMove Q e f o a b z e := by
  obtain ⟨rb,ra⟩ := product_axes ba
  rcases p.split rb with hb|nb
  · obtain rfl := p.pin hb
    exact panel_flat p ra rb (product_axis ba) (.inl rfl)
      (.inr rfl) (.inl (p.incidence.rays.single ba (p.times_zero_left ra)))
  obtain ⟨_,_,_,bl,lb,_⟩ := p.two_sided_inverse rb nb
  exact panel_balance p ba lb bl lb

theorem panel_right (p : Spine Q e f o) (ab : Times Q e f a b z) :
    PanelMove Q e f o a b e z := by
  obtain ⟨ra,rb⟩ := product_axes ab
  rcases p.split ra with ha|na
  · obtain rfl := p.pin ha
    exact panel_flat p ra rb (.inl rfl) (product_axis ab)
      (.inl rfl) (.inr (p.incidence.rays.single ab (p.times_zero_left rb)))
  obtain ⟨_,_,_,al,la,_⟩ := p.two_sided_inverse ra na
  exact panel_balance p la ab la al

theorem panel_unfold (p : Spine Q e f o) (ab : Times Q e f a b z) :
    PanelMove Q e f o e z a b := by
  obtain ⟨ra,rb⟩ := product_axes ab
  rcases p.split ra with ha|na
  · obtain rfl := p.pin ha
    exact panel_flat p (.inl rfl) (product_axis ab) ra rb
      (.inr (p.incidence.rays.single ab (p.times_zero_left rb))) (.inl rfl)
  obtain ⟨_,_,_,al,la,_⟩ := p.two_sided_inverse ra na
  exact panel_balance p (p.unit_right ra) (p.inverse_undo la ab) al la

end

/-! ## NativeHomogeneousStrip -/
section
open NativeIncidenceDiagram (Area)
open NativeIncidencePlane (Origin Radial Grid)
open AreaLaw
open PencilMoves (zero_axis)
open PencilMoves (product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f g x y z w o a b c r s u v l d : X}
variable {S : X → X → Prop}

def Strip (Q : X → X → Prop) (e f x y z : X) :=
  Radial Q e z ∧ ShearPath Q e x y z f

theorem strip_diagonal (p : Spine Q e f o) (gx : Grid Q e f a o x) (gy : Grid Q e f o d y) :
    ∃ z, Strip Q e f x y z := by
  have ro := zero_axis (e:=e) p.origin
  rcases p.split gy.2.1 with hd|nd
  · obtain rfl := p.pin hd
    exact ⟨_,ro,shear_collapsed p (.inr (p.incidence.strip _ _ _ p.origin gy)) (.inl rfl)⟩
  obtain ⟨_,_,_,dl,ld,_⟩ := p.two_sided_inverse gy.2.1 nd
  obtain ⟨z,da⟩ := p.product gy.2.1 gx.1
  have gz := p.row_zero (product_axis da)
  have gf := p.incidence.mark p.origin
  have ee := p.unit_left (show Radial Q e e from .inl rfl)
  obtain ⟨_,neg⟩ := (Seed.moves p.incidence p.moves).solve p.origin gf.2.1 ro
  obtain ⟨_,gn⟩ := p.incidence.make p.moves ro
    ((p.incidence.projective_plus p.moves _ _ _).mpr neg).2.1
  refine ⟨z,gz.1,fun _ h g => ?_⟩
  exact (balance_turn p (p.unit_left gz.1) ee ee ee gz gf gz gn neg h).mpr
    ((balance_turn p da ld dl ld gx gy gz gn neg h).mp g)

theorem strip_horizontal (p : Spine Q e f o) (gx : Grid Q e f a o x) (gy : Grid Q e f c d y) :
    ∃ z, Strip Q e f x y z := by
  have ro := zero_axis (e:=e) p.origin
  rcases p.split gx.1 with ha|na
  · obtain rfl := p.pin ha
    exact ⟨_,ro,shear_collapsed p (.inl (p.incidence.strip _ _ _ p.origin gx)) (.inl rfl)⟩
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨_,rk,ka,_⟩ := p.divide_right gx.1 na gy.1
  obtain ⟨_,gv⟩ := p.incidence.make p.moves ro gy.2.1
  have restore := balance_along p gv gx gy ka (p.times_zero_right rk)
    (ops.commute p.origin (ops.plus_zero gy.1 p.origin)) (ops.plus_zero gy.2.1 p.origin)
  obtain ⟨_,r,path⟩ := strip_diagonal p gx gv
  exact ⟨_,r,fun _ h g => path _ h (h.right (column_reverse p restore) g)⟩

theorem strip_pivot (p : Spine Q e f o) (gx : Grid Q e f a b x) (gy : Grid Q e f c d y)
    (nd : ¬ Origin Q d) : ∃ z, Strip Q e f x y z := by
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨_,rk,kd,_⟩ := p.divide_right gy.2.1 nd gx.2.1
  obtain ⟨_,kc⟩ := p.product rk gy.1
  obtain ⟨_,s⟩ := ops.solve p.origin (product_axis kc) gx.1
  have gu := p.row_zero ((p.incidence.projective_plus p.moves _ _ _).mpr s).2.1
  have restore := balance_along p gu gy gx kc kd (ops.commute p.origin s)
    (ops.commute p.origin (ops.plus_zero gx.2.1 p.origin))
  obtain ⟨_,r,path⟩ := strip_horizontal p gu gy
  exact ⟨_,r,fun _ h g => path _ h (h.left (column_reverse p restore) g)⟩

theorem strip_total (p : Spine Q e f o) (x y : X) : ∃ z, Strip Q e f x y z := by
  obtain ⟨_,_,gx⟩ := p.cover x
  obtain ⟨_,_,gy⟩ := p.cover y
  rcases p.split gx.2.1 with hb|nb
  · exact strip_horizontal p (p.pin hb ▸ gx) gy
  rcases p.split gy.2.1 with hd|nd
  · obtain rfl := p.pin hd
    have ops := Seed.moves p.incidence p.moves
    obtain ⟨_,s⟩ := ops.sum_exists p.origin gy.1 gx.1
    obtain ⟨_,gv⟩ := p.incidence.make p.moves s.1 gx.2.1
    have step := balance_along p gy gx gv (p.unit_left gx.1) (p.unit_left gx.2.1)
      s (ops.commute p.origin (ops.plus_zero gx.2.1 p.origin))
    obtain ⟨_,r,path⟩ := strip_pivot p gx gv nb
    exact ⟨_,r,fun _ h g => path _ h (h.right step g)⟩
  exact strip_pivot p gx gy nd

theorem shear_reflect (p : Spine Q e f o) (path : ShearPath Q e x y u v) :
    ShearPath Q e u v x y := by
  intro S h s
  exact path (fun a b => S a b → S x y)
    ⟨fun col g l => g (h.left (column_reverse p col) l),
     fun col g l => g (h.right (column_reverse p col) l),
     fun g l => g (h.flat l)⟩ (fun g => g) s

theorem strip_iff (p : Spine Q e f o) (comm : Abelian Q e f) : Agree (Strip Q e f) (Area Q e f) := by
  intro x y z
  have sound {w} (g : Strip Q e f x y w) : Area Q e f x y w := by
    have ops := Seed.moves p.incidence p.moves
    have base := (area_by_columns p (p.row_zero g.1) (p.incidence.mark p.origin)
      (p.unit_right g.1) (p.times_zero_left (zero_axis p.origin)) w).mpr
        (ops.commute p.origin (ops.plus_zero g.1 p.origin))
    exact (shear_reflect p g.2).area p comm base
  refine ⟨sound,fun ar => ?_⟩
  obtain ⟨_,g⟩ := strip_total p x y
  exact area_single p (sound g) ar ▸ g

end

/-! ## NativeHomogeneousOrbit -/
section
open NativeIncidencePlane (Grid)
open AreaLaw
open PencilMoves (cancel_factor)
open PencilMoves (product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f g x y z w o a b c s t u v d m : X}
variable {S : X → X → Prop}

theorem shear_twin (p : Spine Q e f o) (gx : Grid Q e f a b x) (gu : Grid Q e f a b u)
    (y : X) : AlongColumn Q e x y u := by
  have m := Seed.moves p.incidence p.moves
  obtain ⟨_,_,gy⟩ := p.cover y
  exact balance_along p gx gy gu (p.times_zero_left gy.1) (p.times_zero_left gy.2.1)
    (m.plus_zero gx.1 p.origin) (m.plus_zero gx.2.1 p.origin)

theorem panel_trans (p : Spine Q e f o) (g : PanelMove Q e f o a b c d)
    (h : PanelMove Q e f o c d u v) : PanelMove Q e f o a b u v := by
  obtain ⟨_,_,_,_,ga,gb,gc,gd,left⟩ := g
  obtain ⟨_,_,_,_,hc,hd,hu,hv,right⟩ := h
  exact ⟨_,_,_,_,ga,gb,hu,hv,fun S s start => right S s
    (s.right (shear_twin p gd hd _) (s.left (shear_twin p gc hc _) (left S s start)))⟩

theorem shear_class (p : Spine Q e f o) (comm : Abelian Q e f)
    (g : Strip Q e f x y z) (h : Strip Q e f u v w) :
    ShearPath Q e x y u v ↔ z=w := by
  refine ⟨fun t => area_single p (t.area p comm ((strip_iff p comm _ _ _).mp g))
    ((strip_iff p comm _ _ _).mp h),?_⟩
  rintro rfl
  exact fun S s a => shear_reflect p h.2 S s (g.2 S s a)

def PanelPin (Q : X → X → Prop) (e f o : X) :=
  ∀ z, PanelMove Q e f o e e z e → z=e

theorem panel_abelian (p : Spine Q e f o) (pin : PanelPin Q e f o) : Abelian Q e f := by
  intro x y z xy
  obtain ⟨rx,ry⟩ := product_axes xy
  rcases p.split rx with hx|nx
  · obtain rfl := p.pin hx
    exact (p.incidence.rays.single (p.times_zero_left ry) xy) ▸ p.times_zero_right ry
  rcases p.split ry with hy|ny
  · obtain rfl := p.pin hy
    exact (p.incidence.rays.single (p.times_zero_right rx) xy) ▸ p.times_zero_left rx
  obtain ⟨_,ri,ni,xi,ix,_⟩ := p.two_sided_inverse rx nx
  obtain ⟨_,rj,nj,yj,jy,_⟩ := p.two_sided_inverse ry ny
  obtain ⟨_,yx⟩ := p.product ry rx
  obtain ⟨_,ji⟩ := p.product rj ri
  obtain ⟨_,w⟩ := p.product (product_axis ji) (product_axis yx)
  have first := panel_unfold p xi
  have second := panel_balance p yx ji yj jy
  have v := pin _ (panel_trans p (panel_trans p first second) (panel_left p w))
  have inv := p.associate ji (p.inverse_undo ix xy) jy
  exact cancel_factor p.incidence.rays (p.product_nonzero nj ni ji) (v ▸ w) inv ▸ yx

theorem panel_pin_iff (p : Spine Q e f o) : PanelPin Q e f o ↔ Abelian Q e f := by
  refine ⟨panel_abelian p,fun c z v => ?_⟩
  obtain ⟨_,_,_,_,_,_,g,_⟩ := id v
  exact p.incidence.rays.single (p.unit_right g.1)
    (panel_sound p c v (p.unit_left (.inl rfl)))

end

/-! ## NativeTranslationLive -/
section
open NativeIncidencePlane (Origin)
open AreaLaw
open NativeIncidencePlane (Same)
variable {X : Type} {Q : X → X → Prop}
variable {e f i j k x y z w o a s t u v : X}
variable {n : X}
variable {M N : X → X → Prop}

def SkewPoint (Q : X → X → Prop) (e f o x : X) := ¬ Same Q e o x ∧ ¬ Same Q f o x

variable (d : MotionCore Q e f o) (g₀ : Gap Q f o)
include d g₀

theorem axis_live : ¬ Same Q e o e := by
  intro h
  exact d.gap_unit g₀ ((d.gap_unique g₀ (.inl rfl) (image_self Q e o) h) ▸ d.origin)

theorem vertical_zero : Same Q e o f := by
  obtain ⟨_,m,ef,fe,_⟩ := d.exchange
  exact m.same fe (d.bridge_origin m) ef (d.gap_axis g₀)

theorem upright_live : ¬ Same Q f o f := by
  obtain ⟨_,m,ef,_,_⟩ := d.exchange
  exact fun h => axis_live d g₀ (m.flip.same ef (d.bridge_origin m.flip) ef h)

theorem vertical_image (u : Same Q e o x) : ImagePoint Q f o x := by
  obtain ⟨_,m,ef,fe,_⟩ := d.exchange
  obtain ⟨w,mw⟩ := m.left x
  have a := (d.gap_low g₀ _).mpr (m.same ef (d.bridge_origin m) mw u)
  exact image_under m.flip fe (d.bridge_origin m.flip) mw a (fun _ => d.pin_origin) d.origin

omit d g₀ in
theorem image_pair (nx : ¬ Origin Q x) (ny : ¬ Origin Q y) (ho : Origin Q o)
    (i : ImagePoint Q e o x) (j : ImagePoint Q e o y) :
    ∃ N, Generation.Parallel Q N ∧ N o o ∧ N x y := by
  rcases i with rfl|⟨_,m,mo,mx⟩
  · exact (nx ho).elim
  rcases j with rfl|⟨_,n,no',ny'⟩
  · exact (ny ho).elim
  exact ⟨_,chain_parallel (parallel_reverse m) n,⟨o,mo,no'⟩,e,mx,ny'⟩

theorem cannot_align (m : Bridge Q Q M) (me : M e x) (mf : M f y)
    (i : ImagePoint Q k o x) (j : ImagePoint Q k o y) : False := by
  have nx : ¬ Origin Q x := fun h => d.gap_unit g₀ ((m.origin me).mpr h)
  have ny : ¬ Origin Q y := fun h => d.gap_high g₀ ((m.origin mf).mpr h)
  obtain ⟨_,n,no',v⟩ := image_pair nx ny d.origin i j
  have a := m.same me (d.bridge_origin m) mf (vertical_zero d g₀)
  exact axis_live d g₀ (m.flip.same me (d.bridge_origin m.flip) me ((n.compare nx no' v).mpr a))

theorem split_reading (x : X) : Same Q e o x ∨ ¬ Same Q e o x := by
  obtain ⟨a,ia,s,_⟩ := d.read x
  rcases ia with rfl|⟨_,m,mo,ma⟩
  · exact .inl s
  exact .inr fun z => axis_live d g₀
    ((m.compare (d.gap_unit g₀) mo ma).mpr (link z (flip s)))

theorem bridge_visible (m : Bridge Q Q M) (me : M e x) (mf : M f y) :
    ¬ Same Q e o x ∨ ¬ Same Q e o y := by
  rcases split_reading d g₀ x with h|h
  · exact .inr fun t => cannot_align d g₀ m me mf (vertical_image d g₀ h) (vertical_image d g₀ t)
  exact .inl h

end

/-! ## NativeTranslationShift -/
section
open AreaLaw
variable {X : Type} {Q : X → X → Prop}
variable {x y z : X}
variable {M : X → X → Prop}

def SaturateRows (Q M : X → X → Prop) (x y : X) := ∃ z, M x z ∧ SameRow Q z y

end

/-! ## NativeFactorsSwap -/
section
open AreaLaw
variable {X : Type} {Q : X → X → Prop}
variable {k x y z a b u v : X}
variable {D : X → X → Prop}

theorem saturate_bridge (sy : ∀ {x y}, Q x y → Q y x) (d : Bridge Q Q D) :
    Bridge Q Q (SaturateRows Q D) := by
  refine ⟨fun x => ?_,fun y => ?_,?_⟩
  · obtain ⟨z,h⟩ := d.left x
    exact ⟨z,z,h,fun _ => Iff.rfl⟩
  · obtain ⟨z,h⟩ := d.right y
    exact ⟨z,y,h,fun _ => Iff.rfl⟩
  rintro _ _ _ _ ⟨_,a,u⟩ ⟨_,b,v⟩
  exact (d.edge a b).trans ((u _).trans
    ⟨fun k => sy ((v _).mp (sy k)),fun k => sy ((v _).mpr (sy k))⟩)

end

/-! ## NativeRechartMoves -/
section
open AreaLaw
open PencilMoves (zero_axis)
open NativeIncidencePlane (Same)
variable {X : Type} {Q : X → X → Prop}
variable {e f k x y w o a b c r s t u v l : X}
variable {M : X → X → Prop}

def PointScale (Q : X → X → Prop) (e o a x y : X) :=
  (a=o ∧ y=o) ∨ ∃ M, Generation.Parallel Q M ∧ M o o ∧ M e a ∧ M x y

theorem parallel_saturate (m : Generation.Parallel Q M) :
    Generation.Parallel Q (SaturateRows Q M) := by
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨_,v⟩ := m.total x
    exact ⟨_,_,v,fun _ => Iff.rfl⟩
  · intro y
    obtain ⟨_,v⟩ := m.onto y
    exact ⟨_,_,v,fun _ => Iff.rfl⟩
  rintro k _ _ u v nk ⟨b,mx,bu⟩ ⟨c,my,cv⟩
  have l : Same Q k b u := fun w _ => bu w
  have r : Same Q k c v := fun w _ => cv w
  exact (m.compare nk mx my).trans
    ⟨fun t => link (flip l) (link t r),fun t => link l (link t (flip r))⟩

theorem point_scale (p : Spine Q e f o) (a x y : X) :
    PointScale Q e o a x y ↔ ProjectiveScale Q e a x y := by
  obtain ⟨_,_,gx⟩ := p.cover x
  constructor
  · rintro (⟨rfl,rfl⟩|⟨_,m,mo,ma,mx⟩)
    · exact (p.incidence.projective_scale p.moves _ _ _).mpr
        ⟨zero_axis p.origin,_,_,_,_,gx,p.times_zero_left gx.1,
          p.times_zero_left gx.2.1,p.row_zero (zero_axis p.origin)⟩
    exact move_scale p m mo ma mx
  intro s
  obtain ⟨_,_,ab,ac,gy⟩ := scaled_axes p gx s
  rcases p.split s.1 with ha|na
  · obtain rfl := p.pin ha
    obtain rfl := p.incidence.rays.single ab (p.times_zero_left gx.1)
    obtain rfl := p.incidence.rays.single ac (p.times_zero_left gx.2.1)
    exact .inl ⟨rfl,p.pin (fun w t => p.origin w ((p.labels gy (p.row_zero (zero_axis p.origin)) w).mp t))⟩
  obtain ⟨_,m,mo,ma⟩ := p.normalize s.1 na
  obtain ⟨_,mx⟩ := m.total x
  obtain ⟨_,_,ab',ac',gu⟩ := scaled_axes p gx (move_scale p m mo ma mx)
  obtain rfl := p.incidence.rays.single ab ab'
  obtain rfl := p.incidence.rays.single ac ac'
  exact .inr ⟨_,parallel_saturate m,⟨_,mo,fun _ => Iff.rfl⟩,
    ⟨_,ma,fun _ => Iff.rfl⟩,_,mx,p.labels gu gy⟩

end

/-! ## NativeFactorsResidual -/
section
open NativeIncidencePlane (Times)
open AreaLaw
variable {X : Type} {Q : X → X → Prop}
variable {e f g x y o a b c u l : X}

theorem scale_pairing_left (p : Spine Q e f o) (h : ProjectiveScale Q e a x u)
    (g : Projective.pairing Q e x y b) (m : Times Q e f a b c) :
    Projective.pairing Q e u y c := by
  rcases (point_scale p _ _ _).mpr h with ⟨rfl,rfl⟩|⟨_,l,lo,la,lx⟩
  · exact p.incidence.rays.single (p.times_zero_left g.1) m ▸ origin_pair p y
  exact pair_left p l lo la lx g m

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

/-! ## ReturnExposureAdjoint -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation AreaLaw
open NativeIncidencePlane (Times)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d x y u : X}
open OrbitTest
open RayCycle Temperature
variable {g : X}

theorem ev_scale_right (p : Spine Q e f o) (sy : ProjectiveScale Q e a y u)
    (adj : Adjoint Q e f a b) (xy : Projective.pairing Q e x y c)
    (cb : Times Q e f c b d) : Projective.pairing Q e x u d := by
  obtain ⟨_,rv,yx,_⟩ := pair_value p y x
  obtain ⟨_,av⟩ := p.product sy.1 rv
  obtain ⟨_,_,xu,_⟩ := pair_value p x u
  have g := pair_hermitian p (scale_pairing_left p sy yx av) xu
  exact adjoint_unique p g (Adjoint.product p adj (pair_hermitian p yx xy) av cb) ▸ xu

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation

/-! ## NativeSightColumn -/
section
open NativeIncidencePlane (Origin Radial)
open AreaLaw
open NativeIncidencePlane (Same)
variable {X : Type} {Q : X → X → Prop}
variable {e f g k x y z w o a b r s t u v l d m n : X}
variable {M : X → X → Prop}

def ColumnAccess (Q : X → X → Prop) (e o : X) :=
  ∀ a, Radial Q e a → (∃ D, Dilation Q D ∧ D e a) ∧
    ∀ b, PointScale Q e o a e b ↔ b=a

theorem ColumnAccess.unit (g : ColumnAccess Q e o) (s : SameRow Q x e) : x=e :=
  ((g e (.inl rfl)).2 x).mp (.inr ⟨_,parallel_saturate (unchanged Q),
    ⟨_,rfl,fun _ => Iff.rfl⟩,⟨_,rfl,fun _ => Iff.rfl⟩,⟨_,rfl,fun t => (s t).symm⟩⟩)

theorem ColumnAccess.collapse (g : ColumnAccess Q e o) (ho : Origin Q o)
    (he : Origin Q e) (x : X) : x=o := by
  have rx : Radial Q e x := .inr fun ⟨t,h,_⟩ => he t h
  have oe := g.unit (x:=o) (fun t => ⟨fun h => (ho t h).elim,fun h => (he t h).elim⟩)
  rcases ((g x rx).2 x).mpr rfl with ⟨h,_⟩|⟨_,m,mo,mx,_⟩
  · exact h
  exact (((g x rx).2 o).mp (.inr ⟨_,m,mo,mx,oe ▸ mo⟩)).symm

theorem ColumnAccess.active (g : ColumnAccess Q e o) (ho : Origin Q o)
    (hit : Q x y) : ¬ Origin Q e := fun he => ho y (g.collapse ho he x ▸ hit)

theorem ColumnAccess.low (g : ColumnAccess Q e o) (ho : Origin Q o)
    (m : Slide Q f M) (me : M o e) (rx : Radial Q e x) : Same Q f o x := by
  rcases ((g x rx).2 x).mpr rfl with ⟨h,_⟩|⟨_,d,doo,dx,_⟩
  · exact h.symm ▸ (ident : Same Q f o o)
  intro t rt
  refine ⟨fun k => (ho t k).elim,?_⟩
  intro k
  have nf : ¬ Origin Q f := by
    intro hf
    apply g.active ho k
    intro y l
    exact ho y ((m.along me y (.inr fun ⟨u,w,_⟩ => hf u w)).mpr l)
  exact ((d.compare nf doo dx).mp (m.along me) t rt).mpr k

theorem ColumnAccess.pin (g : ColumnAccess Q e o) (ne : ¬ Origin Q e)
    (symm : ∀ x y, Q x y → Q y x)
    (zero : ∀ x, Same Q f o x → Same Q e o x → x=o)
    (m : Slide Q f M) (me : M o e) (l : Same Q f o x) (h : Same Q e e x) : x=e := by
  obtain ⟨b,r⟩ := m.onto x
  have bo := zero b (link l (flip (m.along r))) ((m.compare ne me r).mpr h)
  subst b
  apply g.unit
  intro t
  have ok (nt : ¬ Origin Q t) := (m.compare nt r me).mp ident t (.inl rfl)
  exact ⟨fun v => (ok fun z => z x (symm _ _ v)).mp v,
    fun v => (ok fun z => z e (symm _ _ v)).mpr v⟩

theorem ColumnAccess.identify (g : ColumnAccess Q e o) (ho : Origin Q o)
    (symm : ∀ x y, Q x y → Q y x)
    (zero : ∀ x, Same Q f o x → Same Q e o x → x=o)
    (m : Slide Q f M) (me : M o e)
    (rx : Radial Q e x) (ra : Radial Q e a) (same : Same Q e a x) : x=a := by
  have low := g.low ho m me rx
  rcases ((g a ra).2 a).mpr rfl with ⟨h,_⟩|⟨N,n,no,na,_⟩
  · subst a
    exact zero x low same
  have force (ne : ¬ Origin Q e) : x=a := by
    have nf : ¬ Origin Q f := by
      intro hf
      apply ne
      intro y l
      exact ho y ((m.along me y (.inr fun ⟨u,w,_⟩ => hf u w)).mpr l)
    obtain ⟨b,nb⟩ := n.onto x
    have be := g.pin ne symm zero m me ((n.compare nf no nb).mpr low)
      ((n.compare ne na nb).mpr same)
    exact ((g a ra).2 x).mp (.inr ⟨_,n,no,na,be ▸ nb⟩)
  have row : SameRow Q a x := fun t =>
    ⟨fun h => (force (g.active ho h)).symm ▸ h,fun h => force (g.active ho h) ▸ h⟩
  exact ((g a ra).2 x).mp (.inr ⟨_,parallel_saturate n,⟨_,no,fun _ => Iff.rfl⟩,
    ⟨_,na,fun _ => Iff.rfl⟩,⟨_,na,row⟩⟩)

end

/-! ## NativeSightSite -/
section
open NativeIncidencePlane (Origin Radial)
open AreaLaw
open PencilMoves (zero_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e x o a c r t m : X}
variable {h : X}

theorem ColumnAccess.anchor (c : ColumnAccess Q e o) (ho : Origin Q o)
    (r : SameRow Q x o) : x=o := by
  have hx : Origin Q x := fun t h => ho t ((r t).mp h)
  have rx : Radial Q e x := zero_axis hx
  rcases ((c x rx).2 x).mpr rfl with ⟨h,_⟩|⟨_,m,mo,a,_⟩
  · exact h
  exact (((c x rx).2 o).mp (.inr ⟨_,parallel_saturate m,⟨_,mo,fun _ => Iff.rfl⟩,
    ⟨_,a,fun _ => Iff.rfl⟩,⟨_,a,r⟩⟩)).symm

end

/-! ## NativeTotalPairs -/
section
open NativeIncidencePlane (Origin Radial)
open AreaLaw
variable {X : Type}
variable {g x y z a b r s t u v m n : X}
variable {K : X → X → X → Prop}
variable {M N : X → X → Prop} {h : X}

theorem LinkedPair.swap (m : LinkedPair K M N) : LinkedPair K N M :=
  ⟨m.2.1,m.1,fun n r z => ⟨(m.2.2 r n z).2,(m.2.2 r n z).1⟩⟩

theorem LinkedPair.zero (m : LinkedPair K M N) (a : M x u) :
    Origin (Links K) x ↔ Origin (Links K) u := by
  constructor
  · intro h v g
    obtain ⟨_,b⟩ := m.2.1.2.1 v
    exact h _ ((m.link a b).mpr g)
  intro h y g
  obtain ⟨_,b⟩ := m.2.1.1 y
  exact h _ ((m.link a b).mp g)

theorem LinkedPair.dilate (m : LinkedPair K M N) :
    Dilation (Links K) (fun x y => Radial (Links K) x y ∧ SaturateRows (Links K) M x y) := by
  refine ⟨?_,fun h => h.1,?_⟩
  · intro x
    obtain ⟨_,v⟩ := m.1.1 x
    obtain ⟨_,r,s⟩ := m.1.aligned v
    exact ⟨_,r,_,v,fun t => (s t).symm⟩
  exact fun n h a b => ((parallel_saturate m.parallel).compare n a.2 b.2).mp h

end

/-! ## NativeTotalAction -/
section
open NativeIncidencePlane (Origin)
open AreaLaw
variable {X : Type}
variable {x z o m : X}
variable {K : X → X → X → Prop}
variable {M N : X → X → Prop} {h : X}

theorem LinkedPair.fixes (m : LinkedPair K M N) (z : Origin (Links K) o)
    (pin : ∀ {x}, Origin (Links K) x → x=o) : M o o := by
  obtain ⟨_,h⟩ := m.1.1 o
  exact pin ((m.zero h).mp z) ▸ h

end

/-! ## NativeTotalBasis -/
section
open NativeIncidencePlane (Origin Radial)
open AreaLaw
open PencilMoves (zero_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f g j k x y z o a b r s t u v l m : X}
variable {q : X}
variable {K : X → X → X → Prop}
variable {M N D : X → X → Prop} {h : X}

def Partner (K : X → X → X → Prop) (x y : X) := ∃ M N, LinkedPair K M N ∧ M x y

def AxisOrbit (K : X → X → X → Prop) (e o : X) :=
  (∀ a, Aligned (Links K) e a → a=o ∨ Partner K e a) ∧
  ∀ a b, Partner K e a → Partner K e b → Radial (Links K) a b

def Orient (K : X → X → X → Prop) (e : X) :=
  ∀ x, ∃ y, LabelOrbit K x y ∧ Aligned (Links K) e y

def StableSwap (K : X → X → X → Prop) (e f : X) :=
  ∃ D, Transport K D ∧ D e f ∧ D f e ∧
    ∀ k j x y, ¬ Origin (Links K) k → D k j → SameRow (Links K) k j →
      Partner K k x → D x y → SameRow (Links K) x y

def Trial (K : X → X → X → Prop) (e f o : X) :=
  ConstantRow K o e ∧ Origin (Links K) o ∧ AxisOrbit K e o ∧ Orient K e ∧ StableSwap K e f

theorem Partner.aligned (m : Partner K x y) : Aligned (Links K) x y := by
  obtain ⟨_,_,p,h⟩ := m
  exact p.1.aligned h

theorem Partner.live (m : Partner K x y) (nx : ¬ Origin (Links K) x) : ¬ Origin (Links K) y := by
  obtain ⟨_,_,p,h⟩ := m
  exact fun z => nx ((p.zero h).mpr z)

theorem AxisOrbit.pin (a : AxisOrbit K e o) (ne : ¬ Origin (Links K) e)
    (hx : Origin (Links K) x) : x=o :=
  (a.1 x ⟨_,zero_axis hx,fun _ => Iff.rfl⟩).elim id (fun m => (m.live ne hx).elim)

theorem AxisOrbit.regular (a : AxisOrbit K e o) (ne : ¬ Origin (Links K) e)
    (z : Origin (Links K) o) (b : Aligned (Links K) e x)
    (r : SameRow (Links K) x y) : y=x := by
  have by' : Aligned (Links K) e y := by
    obtain ⟨_,g,s⟩ := b
    exact ⟨_,g,fun t => (s t).trans (r t)⟩
  rcases a.1 x b with eq|l
  · subst x
    exact a.pin ne (fun t h => z t ((r t).mpr h))
  rcases a.1 y by' with eq|m
  · subst y
    exact (l.live ne (fun t h => z t ((r t).mp h))).elim
  exact (a.2 y x m l).elim id fun no => (l.live ne fun t h => no ⟨t,(r t).mp h,h⟩).elim

theorem total_constant_dilation (z : Origin Q o) : Dilation Q (fun _ y => y=o) := by
  refine ⟨fun _ => ⟨_,rfl⟩,?_,?_⟩
  · rintro _ _ rfl
    exact zero_axis z
  rintro _ _ _ _ _ _ _ rfl rfl
  exact ident

theorem AxisOrbit.column (a : AxisOrbit K e o) (ne : ¬ Origin (Links K) e)
    (z : Origin (Links K) o) : ColumnAccess (Links K) e o := by
  intro x r
  have b : Aligned (Links K) e x := ⟨_,r,fun _ => Iff.rfl⟩
  have cover := a.1 x b
  constructor
  · rcases cover with h|⟨_,_,p,s⟩
    · exact ⟨_,total_constant_dilation z,h⟩
    exact ⟨_,p.dilate,r,_,s,fun _ => Iff.rfl⟩
  intro y
  constructor
  · rintro (⟨u,v⟩|⟨_,p,_,q,t⟩)
    · exact v.trans u.symm
    apply a.regular ne z b
    intro j
    have eq (nj : ¬ Origin (Links K) j) := (p.compare nj q t).mp ident j (.inl rfl)
    exact ⟨fun h => (eq fun k => k x (links_swap h)).mp h,fun h => (eq fun k => k y (links_swap h)).mpr h⟩
  rintro rfl
  rcases cover with h|⟨_,_,p,s⟩
  · exact .inl ⟨h,h⟩
  exact .inr ⟨_,p.parallel,p.fixes z (fun h => a.pin ne h),s,s⟩

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation AreaLaw

/-! ## ClosureMarkTransfer -/
section
variable {X : Type} {K : X → X → X → Prop}
variable {f h i m x y : X}
open OrbitTest
open RayCycle Temperature
open NativeIncidencePlane (Same)

theorem cm_partner_same (pi : Partner K f i) (x y : X) :
    Same (Links K) i x y ↔ Same (Links K) f x y := by
  obtain ⟨_,_,m,fi⟩ := pi
  exact ⟨fun h _ rt => total_on_line h (total_on_axis (linked_reverse m) fi
      ⟨_,rt,fun _ => Iff.rfl⟩),
    fun h _ rt => total_on_line h (total_on_axis m fi ⟨_,rt,fun _ => Iff.rfl⟩)⟩

end

/-! ## BinaryReturnReframe -/
section
variable {X : Type} {K : X → X → X → Prop}
variable {f h i m : X}
open OrbitTest
open RayCycle Temperature
variable {M : X → X → Prop}
local notation "L" => Links K

theorem br_slide (pi : Partner K f i) : Slide L f M ↔ Slide L i M :=
  ⟨fun m => ⟨m.toParallel,fun h => (cm_partner_same pi _ _).mpr (m.along h)⟩,
   fun m => ⟨m.toParallel,fun h => (cm_partner_same pi _ _).mp (m.along h)⟩⟩

end

/-! ## RelationalTranslate -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {K : X → X → X → Prop}
variable {e o d k m x y : X}
open OrbitTest
open RayCycle Temperature
variable {D : X → X → Prop}
variable {M : X → X → Prop}
local notation "L" => Links K

/-- The one observed slide and the symmetries supply translations
    from the origin to every point, without first introducing addition. -/
theorem rl_translate (ho : Origin L o) (live : ¬ Origin L e) (ax : AxisOrbit K e o)
    (orient : Orient K e) (m : Generation.Parallel L M) (me : M o e) (x : X) :
    ∃ T, Generation.Parallel L T ∧ T o x := by
  obtain ⟨y,⟨D,d,xy⟩,ay⟩ := orient x
  have br := Transport.links d
  rcases ax.1 y ay with eq|⟨A,B,p,ey⟩
  · subst y
    have xo := ax.pin live ((br.origin xy).mpr ho)
    subst x
    exact ⟨_,parallel_join m m,_,me,me⟩
  obtain ⟨k,ok⟩ := d.1 o
  have ko := ax.pin live ((br.origin ok).mp ho)
  subst k
  have op := parallel_join m (parallel_reverse p.parallel)
  exact ⟨_,transport_parallel br.flip op,o,y,ok,⟨e,me,ey⟩,xy⟩

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

/-! ## NativeOrbitReturnActions -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation AreaLaw
variable {X : Type} {K : X → X → X → Prop}
variable {e o x y a r z k n : X}

def AxisCover (K : X → X → X → Prop) (e o : X) :=
  ∀ a, Aligned (Links K) e a → a=o ∨ Partner K e a

theorem pair_self (K : X → X → X → Prop) (x : X) : Partner K x x := by
  have m : LineMotion (Links K) Eq :=
    ⟨fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩,by rintro _ _ rfl _; exact Iff.rfl⟩
  exact ⟨Eq,Eq,⟨m,m,by rintro _ _ _ _ rfl rfl _; exact ⟨Iff.rfl,Iff.rfl⟩⟩,rfl⟩

theorem pair_back (p : Partner K x y) : Partner K y x := by
  obtain ⟨_,_,m,h⟩ := p
  exact ⟨_,_,linked_reverse m,h⟩

theorem pair_then (p : Partner K x y) (r : Partner K y z) : Partner K x z := by
  obtain ⟨_,_,m,h⟩ := p
  obtain ⟨_,_,n,k⟩ := r
  exact ⟨_,_,linked_join m n,y,h,k⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation AreaLaw

/-! ## LocalReflectionOne -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {K : X → X → X → Prop}
variable {e o a m x u : X}
open OrbitTest
open RayCycle Temperature
open NativeIncidencePlane (Same)
variable {M N : X → X → Prop}

theorem lr_read (ho : Origin (Links K) o) (cov : AxisCover K e o)
    (p : SymmetryPairing K e x e a) : Same (Links K) e x a := by
  intro u ru
  rcases cov u ⟨_,ru,fun _ => Iff.rfl⟩ with eq|⟨M,N,m,eu⟩
  · subst u
    exact ⟨fun hit => (ho x (links_swap hit)).elim,fun hit => (ho a (links_swap hit)).elim⟩
  exact p.2 _ _ _ _ m eu eu

end

/-! ## LocalScan -/
section
variable {X : Type} {K : X → X → X → Prop}
variable {e m x v t : X}
open OrbitTest
open RayCycle Temperature
variable {M N : X → X → Prop}

theorem lg_move (edge : Links K e t) (pt : Partner K e t)
    (px : Partner K e x) : ∃ v, Partner K e v ∧ Links K x v := by
  obtain ⟨M,N,m,ex⟩ := px
  obtain ⟨v,tv⟩ := m.2.1.1 t
  exact ⟨_,pair_then pt ⟨_,_,m.swap,tv⟩,(m.link ex tv).mp edge⟩

end

/-! ## RelationalRound -/
section
open NativeIncidencePlane (Origin Radial)
open PencilMoves (zero_axis)
variable {X : Type} {K : X → X → X → Prop}
variable {e o a b c d h j x w t : X}
open OrbitTest
open RayCycle Temperature
local notation "L" => Links K

theorem rl_axes_from
    (rad : ∀ {a}, Radial L e a → a=o ∨ Partner K e a ∧ ∀ b, SameRow L a b → b=a)
    (ho : Origin L o) (ne : ¬ Origin L e) : AxisOrbit K e o := by
  have cover (x : X) (a : Aligned L e x) : x=o ∨ Partner K e x := by
    obtain ⟨a,ra,row⟩ := a
    rcases rad ra with eq|⟨pa,pin⟩
    · subst a
      have hx : Origin L x := fun t h => ho t ((row t).mpr h)
      exact .inl ((rad (zero_axis hx)).resolve_right (fun w => w.1.live ne hx))
    exact .inr ((pin x row).symm ▸ pa)
  refine ⟨cover,?_⟩
  intro a b ea eb
  obtain ⟨c,r,row⟩ := (pair_then (pair_back ea) eb).aligned
  obtain ⟨d,rd,db⟩ := eb.aligned
  have pin := ((rad rd).resolve_left (fun eq =>
    eb.live ne (fun t h => ho t (eq ▸ (db t).mpr h)))).2
  have h := pin b db
  have j := pin c (fun t => (db t).trans (row t).symm)
  exact (j.trans h.symm) ▸ r

end

/-! ## ReturnGrowOrient -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o a b c d m x y z u v t : X}
open OrbitTest
open RayCycle Temperature
variable {D : X → X → Prop}

theorem gr_orient (s : Equivalent Q (Links (sx_edges Q e o)))
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y) : Orient (sx_edges Q e o) e := by
  intro x
  obtain ⟨a,D,d,xa,ea⟩ := turn x
  have t : Transport (sx_edges Q e o) D := by
    refine ⟨d.left,d.right,?_⟩
    intro u v b c ub vc
    exact sx_rows (d.edge ub vc) (d.origin ub)
  exact ⟨a,⟨D,t,xa⟩,(aligned_change s _ _).mp ea⟩

theorem gr_axes (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (ne : ¬ Origin Q e) (loc : ct_axis Q e o) : AxisOrbit (sx_edges Q e o) e o := by
  have s := sx_graph sym zero ne
  apply rl_axes_from _ ((s.origin o).mp zero) (fun z => ne ((s.origin e).mpr z))
  intro a ra
  rcases loc.2 a ((s.radial _ _).mpr ra) with eq|⟨⟨_,_,m,ea⟩,pin⟩
  · exact .inl eq
  exact .inr ⟨⟨_,_,sc_link sym s m,ea⟩,fun b row =>
    pin b fun t => (s a t).trans ((row t).trans (s b t).symm)⟩

end

/-! ## ReturnResidualOrbit -/
section
open NativeIncidencePlane (Origin)
open PencilMoves (zero_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e o a b d h m x y z t : X}
open OrbitTest
open RayCycle Temperature
variable {M N : X → X → Prop}

theorem rs_orbit (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o) (ne : ¬ Origin Q e)
    (h : ct_axis Q e o) : AxisOrbit (sx_edges Q e o) e o := by
  have s := sx_graph sym zero ne
  apply rl_axes_from _ ((s.origin o).mp zero) (fun z => ne ((s.origin e).mpr z))
  intro a ra
  rcases h.2 _ ((s.radial _ _).mpr ra) with eq|⟨⟨_,_,p,ea⟩,pin⟩
  · exact .inl eq
  exact .inr ⟨⟨_,_,sc_link sym s p,ea⟩,fun x row =>
    pin x (fun t => (s _ _).trans ((row t).trans (s _ _).symm))⟩

theorem rs_names (zero : Origin Q o) (ne : ¬ Origin Q e)
    (h : ct_axis Q e o) : DistinctAxis Q e := by
  intro x y rx row
  rcases h.2 x rx with eq|⟨_,pin⟩
  · subst x
    have oy : Origin Q y := fun t yq => zero _ ((row t).mp yq)
    rcases ct_partner h (zero_axis oy) with eq|⟨_,_,m,ey⟩
    · exact eq
    exact (ne ((sc_origin m ey).mpr oy)).elim
  exact pin y (fun t => (row t).symm)

variable {Y : Type} {R : Y → Y → Prop} {G : X → Y → Prop} {E O : Y}

theorem rs_orbit_map (d : Bridge Q R G) (de : G e E) (dz : G o O)
    (sep : ∀ a b, SameRow R a b → a=b) (h : ct_axis Q e o) :
    ct_axis R E O := by
  refine ⟨ex_return_map d de h.1,?_⟩
  intro a ra
  obtain ⟨x,dx,_,rx⟩ := d.flip.ray de ra
  rcases ct_partner h rx with eq|⟨M,N,m,ex⟩
  · subst x
    exact .inl (sep _ _ (d.same_row dx dz))
  exact .inr ⟨⟨_,_,ir_pair d m,e,x,de,dx,ex⟩,fun b row => (sep a b row).symm⟩

end

/-! ## SymmetryTrackReach -/
section
open NativeIncidencePlane (Origin Radial)
open PencilMoves (zero_axis)
variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a h k m x y z v t : X}
open OrbitTest
open RayCycle Temperature
open NativeIncidencePlane (Same)
variable {M : X → X → Prop}
local notation "L" => Links K

/-- A row either meets the marked direction or belongs to the
    other direction. No projected point is prescribed. -/
def sx_reach (Q : X → X → Prop) (e f : X) :=
  ∀ x, (∃ t, Radial Q e t ∧ Q x t) ∨ Aligned Q f x

theorem sx_other (ho : Origin L o) (ax : AxisOrbit K e o)
    (sl : Slide L f M) (oe : M o e) (al : Aligned L f x) :
    Same L e o x := by
  intro t rt
  refine ⟨fun h => (ho _ h).elim,?_⟩
  intro xt
  obtain ⟨U,V,m,et⟩ := (ax.1 t ⟨t,rt,fun _ => Iff.rfl⟩).resolve_left
    (fun eq => ho x (eq ▸ links_swap xt))
  obtain ⟨v,vx⟩ := m.2.1.2.1 x
  have av := (m.2.1.2.2 vx f).mpr al
  exact (ho v ((total_on_line (sl.along oe) av).mpr ((m.link et vx).mpr (links_swap xt)))).elim

theorem sx_contact (ho : Origin L o) (ne : ¬ Origin L e) (ax : AxisOrbit K e o)
    (sl : Slide L f M) (oe : M o e) (ao : M a o) (ae : L a e)
    (reach : sx_reach L e f) : ∃ t, Partner K e t ∧ L e t := by
  rcases reach e with ⟨t,rt,et⟩|al
  · exact ⟨t,(ax.1 _ ⟨_,rt,fun _ => Iff.rfl⟩).resolve_left
      (fun h => ho e (h ▸ links_swap et)),et⟩
  have ef := (ax.1 f (total_aligned_flip al)).resolve_left (by
    intro eq
    subst f
    exact ne (fun t k => ho t ((sl.along oe t (.inr (fun ⟨_,h,_⟩ => ho _ h))).mpr k)))
  have h : Same L e a o := (cm_partner_same ef _ _).mp (sl.along ao)
  exact (ho e ((h e (.inl rfl)).mp ae)).elim

theorem sx_same_contact (ho : Origin L o) (ax : AxisOrbit K e o)
    (rx : Radial L e t) (tx : L x t) (ta : L a t) : Same L e x a := by
  have pt := (ax.1 t ⟨_,rx,fun _ => Iff.rfl⟩).resolve_left (fun eq => ho x (eq ▸ links_swap tx))
  have pin {z y} (rz : Radial L e z) (vt : L y t) (vz : L y z) : t=z := by
    have pz := (ax.1 z ⟨_,rz,fun _ => Iff.rfl⟩).resolve_left (fun eq => ho y (eq ▸ links_swap vz))
    exact (ax.2 t z pt pz).resolve_right fun no => no ⟨y,links_swap vt,links_swap vz⟩
  exact fun z rz => ⟨fun h => (pin rz tx h) ▸ ta,fun h => (pin rz ta h) ▸ tx⟩

theorem sx_project (ho : Origin L o) (ax : AxisOrbit K e o)
    (sl : Slide L f M) (oe : M o e) (pt : Partner K e t) (et : L e t)
    (reach : sx_reach L e f) (x : X) : ∃ a, Radial L e a ∧ Same L e x a := by
  rcases reach x with ⟨z,rz,xz⟩|al
  · obtain ⟨U,V,m,tz⟩ := pair_then (pair_back pt)
      ((ax.1 z ⟨_,rz,fun _ => Iff.rfl⟩).resolve_left (fun eq => ho x (eq ▸ links_swap xz)))
    obtain ⟨a,ea⟩ := m.2.1.1 e
    have pa : Partner K e a := ⟨_,_,m.swap,ea⟩
    exact ⟨a,ax.2 _ _ (pair_self K e) pa,
      sx_same_contact ho ax rz xz (links_swap ((m.link tz ea).mp (links_swap et)))⟩
  exact ⟨o,zero_axis ho,flip (sx_other ho ax sl oe al)⟩

end

/-! ## ReturnBasisTransfer -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f d x t : X}
open OrbitTest
open RayCycle Temperature
variable {M : X → X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {G : X → Y → Prop}
variable {E F A : Y}

theorem rb_slide_map (d : Bridge Q R G) (df : G f F) (sl : Slide Q f M) :
    Slide R F (ir_push G M) := by
  refine ⟨ir_parallel d sl.toParallel,?_⟩
  rintro _ _ ⟨_,_,dx,dy,xy⟩
  exact d.same df dx dy (sl.along xy)

theorem rb_reach_map (d : Bridge Q R G) (de : G e E) (df : G f F)
    (reach : sx_reach Q e f) : sx_reach R E F := by
  intro A
  obtain ⟨x,dx⟩ := d.right A
  rcases reach x with ⟨t,rt,q⟩|al
  · obtain ⟨_,dt,_,rt'⟩ := d.ray de rt
    exact .inl ⟨_,rt',(d.edge dx dt).mp q⟩
  exact .inr ((ir_aligned d df dx).mp al)

end

/-! ## SymmetryTrackReduce -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f h k x t : X}
open OrbitTest
open RayCycle Temperature

theorem sx_reach_move {R : X → X → Prop} (s : Equivalent Q R) (h : sx_reach Q e f) :
    sx_reach R e f := fun x => (h x).imp
  (fun ⟨t,r,k⟩ => ⟨t,(s.radial _ _).mp r,(s _ _).mp k⟩) (aligned_change s _ _).mp

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

/-! ## NativeOrbitReturnProbe -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation AreaLaw
open NativeIncidencePlane (Radial)
variable {X : Type} {K : X → X → X → Prop}
variable {x y t u v a z k j : X}
variable {M N D : X → X → Prop}

def Coupled (K : X → X → X → Prop) (D : X → X → Prop) :=
  (∀ x, ∃ y, D x y) ∧ (∀ y, ∃ x, D x y) ∧
    ∀ {x y u v}, D x u → D y v → ∀ M N, LinkedPair K M N →
      (ProbeHit (Links K) M x y ↔ ProbeHit (Links K) M u v)

theorem Coupled.bridge (c : Coupled K D) : Bridge (Links K) (Links K) D := by
  have l : LineMotion (Links K) Eq :=
    ⟨fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩,by rintro _ _ rfl _; exact Iff.rfl⟩
  have m : LinkedPair K Eq Eq :=
    ⟨l,l,by rintro _ _ _ _ rfl rfl _; exact ⟨Iff.rfl,Iff.rfl⟩⟩
  have read (x y : X) : ProbeHit (Links K) Eq x y ↔ Links K x y :=
    ⟨by rintro ⟨_,rfl,h⟩; exact h,fun h => ⟨_,rfl,h⟩⟩
  exact ⟨c.1,c.2.1,fun xu yv =>
    (read _ _).symm.trans ((c.2.2 xu yv _ _ m).trans (read _ _))⟩

theorem LinkedPair.probe_row (m : LinkedPair K M N) (yt : M y t) (row : SameRow (Links K) y z) :
    ProbeHit (Links K) M x z ↔ Links K x t := by
  obtain ⟨k,kx⟩ := m.2.1.2.1 x
  have eq : Links K k y ↔ Links K k z :=
    ⟨fun h => links_swap ((row k).mp (links_swap h)),fun h => links_swap ((row k).mpr (links_swap h))⟩
  constructor
  · rintro ⟨_,zw,h⟩
    exact (m.swap.link kx yt).mp (eq.mpr ((m.swap.link kx zw).mpr h))
  intro h
  obtain ⟨_,zw⟩ := m.1.1 z
  exact ⟨_,zw,(m.swap.link kx zw).mp (eq.mp ((m.swap.link kx yt).mpr h))⟩

theorem Coupled.stable (c : Coupled K D) (kj : D k j) (row : SameRow (Links K) k j)
    (p : Partner K k x) (xy : D x y) : SameRow (Links K) x y := by
  obtain ⟨M,N,m,kx⟩ := p
  intro v
  obtain ⟨u,uv⟩ := c.2.1 v
  have read : Links K u x ↔ Links K v x :=
    (m.probe_row kx (z:=k) (fun _ => Iff.rfl)).symm.trans
      ((c.2.2 uv kj M N m).trans (m.probe_row kx row))
  apply Iff.trans _ (c.bridge.edge xy uv)
  exact ⟨fun h => links_swap (read.mpr (links_swap h)),fun h => links_swap (read.mp (links_swap h))⟩

theorem LinkedPair.probe_dilate (m : LinkedPair K M N) :
    ProbeHit (Links K) M x y ↔
      ProbeHit (Links K) (fun a b => Radial (Links K) a b ∧ SaturateRows (Links K) M a b) x y := by
  constructor
  · rintro ⟨t,yt,h⟩
    obtain ⟨_,r,row⟩ := m.1.aligned yt
    exact ⟨_,⟨r,t,yt,fun w => (row w).symm⟩,links_swap ((row x).mpr (links_swap h))⟩
  rintro ⟨_,⟨_,t,yt,row⟩,h⟩
  exact ⟨t,yt,links_swap ((row x).mpr (links_swap h))⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation AreaLaw

/-! ## BinaryReturnBase -/
section
variable {X : Type} {K : X → X → X → Prop}
variable {e f o x : X}
open OrbitTest
open RayCycle Temperature
variable {D : X → X → Prop}
variable {M : X → X → Prop}

/-- The geometric argument uses only access to the first pencil,
    preservation of the labels under coupled shifts, and one slide. -/
def br_base (K : X → X → X → Prop) (e f o : X) :=
  (∀ x, Address K e x) ∧ (∀ D, Coupled K D → Transport K D) ∧
    ∃ M, Slide (Links K) f M ∧ M o e

end

/-! ## BinaryReturnNearRaw -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {K : X → X → X → Prop}
variable {e f o m x y v t : X}
open OrbitTest
open RayCycle Temperature
variable {M N : X → X → Prop}
local notation "L" => Links K

/-- A slide from the origin suffices for silence on the other axis. -/
theorem bn_cross (ho : Origin L o) (g : br_base K e f o)
    (ay : Aligned L f y) (px : Partner K e x) : ¬ Links K y x := by
  obtain ⟨_,sl,oe⟩ := g.2.2
  obtain ⟨M,N,m,ex⟩ := px
  obtain ⟨v,vy⟩ := m.2.1.2.1 y
  have av := (m.2.1.2.2 vy f).mpr ay
  exact fun yx => ho v ((total_on_line (sl.along oe) av).mpr
    ((m.link ex vy).mpr (links_swap yx)))

theorem bn_probe (g : br_base K e f o)
    (ho : Origin L o) (cov : AxisCover K e o)
    (ex : Links K e x) : ∃ t, Partner K e t ∧ Links K e t := by
  obtain ⟨t,p⟩ := g.1 x
  have et := links_swap ((lr_read ho cov p e (.inl rfl)).mp (links_swap ex))
  exact ⟨t,(cov t ⟨_,p.1,fun _ => Iff.rfl⟩).resolve_left
    (fun eq => ho e (eq ▸ links_swap et)),et⟩

end

/-! ## ClosureMarkMotion -/
section
variable {X : Type} {K : X → X → X → Prop}
variable {c h k m : X}
open OrbitTest
open RayCycle Temperature
variable {D : X → X → Prop}
variable {M N : X → X → Prop}

theorem cm_reverse (c : Coupled K D) : Coupled K (Reverse D) :=
  ⟨c.2.1,c.1,fun h k M N m => (c.2.2 h k M N m).symm⟩

end

/-! ## RelationalRead -/
section
variable {X : Type} {K : X → X → X → Prop}
variable {m x y u v : X}
open OrbitTest
open RayCycle Temperature
variable {M N : X → X → Prop}
local notation "L" => Links K

theorem rl_probes (same : SameProbes L x y u v) (m : LinkedPair K M N) :
    ProbeHit L M x y ↔ ProbeHit L M u v :=
  m.probe_dilate.trans ((same _ m.dilate).trans m.probe_dilate.symm)

end

/-! ## SymmetryTrackEdges -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o a b d x y : X}
open OrbitTest
open RayCycle Temperature
variable {D : X → X → Prop}

theorem sx_vertex (ho : Origin Q o) : ConstantRow (sx_edges Q e o) o e :=
  fun _ => .inr ⟨ho,rfl⟩

theorem sx_keep (s : Equivalent Q (Links (sx_edges Q e o)))
    (d : Coupled (sx_edges Q e o) D) : Transport (sx_edges Q e o) D := by
  refine ⟨d.1,d.2.1,?_⟩
  intro x y a b xa yb
  exact sx_rows ((s _ _).trans ((d.bridge.edge xa yb).trans (s _ _).symm))
    ((s.origin _).trans ((d.bridge.origin xa).trans (s.origin _).symm))

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

/-! ## NativeOrbitReturnLift -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation AreaLaw
variable {X : Type} {K : X → X → X → Prop}
variable {e x y : X}
variable {D : X → X → Prop}

def RawOrient (K : X → X → X → Prop) (e : X) :=
  ∀ x, ∃ y D, Coupled K D ∧ D x y ∧ Aligned (Links K) e y

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation AreaLaw

/-! ## StateExchangeBase -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e o a b c h i x z : X}
open OrbitTest
open RayCycle Temperature
open NativeIncidencePlane (Same)
variable {D : X → X → Prop}
variable {M : X → X → Prop}
local notation "L" => Links K

/-- Independent readings, one slide and a motion of the first axis
    to the quiet direction. The second image is unrestricted. -/
def se_setup (K : X → X → X → Prop) (e i o : X) (D : X → X → Prop) :=
  let Q := Links K
  Origin Q o ∧ (¬ Origin Q e) ∧ AxisCover K e o ∧ RawOrient K e ∧
  Coupled K D ∧ D e i ∧ D o o ∧
  (∀ x, Same Q i o x ↔ Aligned Q e x) ∧
  (∀ x, Same Q e o x ↔ Aligned Q i x) ∧
  (∀ x, ∃ a, Aligned Q e a ∧ Same Q e x a) ∧
  (∃ M, Slide Q i M ∧ M o e)

theorem se_vertical (h : se_setup K e i o D) (x : X) :
    ∃ a b, D a b ∧ Aligned L e a ∧ Aligned L i b ∧ Same L i x b := by
  obtain ⟨_,_,_,_,c,ei,_,_,_,ad,_⟩ := h
  obtain ⟨z,zx⟩ := c.2.1 x
  obtain ⟨a,aa,za⟩ := ad z
  obtain ⟨b,ab⟩ := c.1 a
  exact ⟨a,b,ab,aa,four_aligned c.bridge ei ab aa,c.bridge.same ei zx ab za⟩

end

/-! ## StateExchangeSlide -/
section
open NativeIncidencePlane (Origin)
open PencilMoves (zero_axis)
variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e o a b c h i l m x y z w u v : X}
open OrbitTest
open RayCycle Temperature
open NativeIncidencePlane (Same)
variable {D : X → X → Prop}
variable {M N : X → X → Prop}
local notation "L" => Links K

theorem se_pin (h : se_setup K e i o D) (hz : Origin L z) : z=o := by
  obtain ⟨_,ne,ax,_⟩ := id h
  exact (ax z ⟨_,zero_axis hz,fun _ => Iff.rfl⟩).resolve_right (fun p => p.live ne hz)

theorem se_live (h : se_setup K e i o D) : ¬ Origin L i := by
  obtain ⟨_,ne,_,_,c,ei,_⟩ := id h
  exact fun z => ne ((c.bridge.origin ei).mpr z)

theorem se_begin (h : se_setup K e i o D) (a : Aligned L e z) :
    ∃ M, Slide L i M ∧ M o z := by
  have ni := se_live h
  have pin : ∀ {z}, Origin L z → z=o := fun {_} => se_pin h
  obtain ⟨ho,_,ax,_,_,_,_,_,_,_,A,s,oe⟩ := id h
  rcases ax z a with rfl|⟨M,N,m,ez⟩
  · refine ⟨Eq,⟨⟨fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩,?_⟩,?_⟩,rfl⟩
    · rintro _ _ _ _ _ _ rfl rfl
      exact Iff.rfl
    rintro _ _ rfl
    exact ident
  exact ⟨_,via_motion (linked_reverse m).parallel ni s,o,e,m.fixes ho pin,oe,ez⟩

theorem se_slide (h : se_setup K e i o D) (p : Same L i x y) :
    ∃ M, Slide L i M ∧ M x y := by
  have ni := se_live h
  obtain ⟨ho,_,_,rot,_,_,_,low,_⟩ := id h
  obtain ⟨a,U,u,xa,aa⟩ := rot x
  obtain ⟨A,s,oa⟩ := se_begin h aa
  obtain ⟨_,ob⟩ := u.1 o
  have oo : U o o := se_pin h ((u.bridge.origin ob).mp ho) ▸ ob
  have r := via_bridge u.bridge s.toParallel
  have v : Generation.Parallel L (Reverse (Via U A)) :=
    ⟨r.onto,r.total,fun n l b => (r.compare n l b).symm⟩
  have xo : Reverse (Via U A) x o := ⟨o,a,oo,oa,xa⟩
  obtain ⟨b,yb⟩ := v.total y
  obtain ⟨_,m,ob⟩ := se_begin h ((low _).mp ((v.compare ni xo yb).mp p))
  exact ⟨_,via_motion v ni m,o,b,xo,ob,yb⟩

/-- Exchange the two readings, using the forward transformation
    on one axis and the inverse on the other. -/
def se_turn (Q D : X → X → Prop) (i x u : X) :=
  (∃ w, D x w ∧ Same Q i w u) ∧ (∃ w, D u w ∧ Same Q i w x)

theorem se_total (h : se_setup K e i o D) (x : X) : ∃ u, se_turn L D i x u := by
  obtain ⟨a,b,ab,aa,_,xb⟩ := se_vertical h x
  obtain ⟨ho,ne,_,_,c,ei,oo,low,high,_⟩ := id h
  obtain ⟨z,xz⟩ := c.1 x
  obtain ⟨_,v,_,_,av,zv⟩ := se_vertical h z
  obtain ⟨_,m,oa⟩ := se_begin h aa
  obtain ⟨u,vu⟩ := m.total v
  obtain ⟨w,uw⟩ := c.1 u
  have au := (m.compare ne oa vu).mp ((high _).mpr av)
  exact ⟨u,⟨z,xz,link zv (m.along vu)⟩,w,uw,
    flip (link xb (c.bridge.same ei ab uw au))⟩

end

/-! ## ReturnGrowTurnBase -/
section
open NativeIncidencePlane (Origin)
open PencilMoves (zero_axis)
variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c h i l m x y z w u v : X}
open OrbitTest
open RayCycle Temperature
open NativeIncidencePlane (Same)
variable {D : X → X → Prop}
variable {M N : X → X → Prop}
local notation "L" => Links K

def gr_setup (K : X → X → X → Prop) (e i o : X) (D : X → X → Prop) :=
  let Q := Links K
  Origin Q o ∧ (¬ Origin Q e) ∧ AxisCover K e o ∧ Orient K e ∧
  Coupled K D ∧ D e i ∧ D o o ∧
  (∀ x, Same Q i o x ↔ Aligned Q e x) ∧
  (∀ x, Same Q e o x ↔ Aligned Q i x) ∧
  (∀ x, ∃ a, Aligned Q e a ∧ Same Q e x a) ∧
  (∃ M, Slide Q i M ∧ M o e)

theorem gr_vertical (h : gr_setup K e i o D) (x : X) :
    ∃ a b, D a b ∧ Aligned L e a ∧ Aligned L i b ∧ Same L i x b := by
  obtain ⟨_,_,_,_,c,ei,_,_,_,ad,_⟩ := h
  obtain ⟨z,zx⟩ := c.2.1 x
  obtain ⟨a,aa,za⟩ := ad z
  obtain ⟨b,ab⟩ := c.1 a
  exact ⟨a,b,ab,aa,four_aligned c.bridge ei ab aa,c.bridge.same ei zx ab za⟩

theorem gr_pin (h : gr_setup K e i o D) (hz : Origin L z) : z=o := by
  obtain ⟨_,ne,ax,_⟩ := id h
  exact (ax z ⟨_,zero_axis hz,fun _ => Iff.rfl⟩).resolve_right (fun p => p.live ne hz)

theorem gr_live (h : gr_setup K e i o D) : ¬ Origin L i := by
  obtain ⟨_,ne,_,_,c,ei,_⟩ := id h
  exact fun z => ne ((c.bridge.origin ei).mpr z)

theorem gr_begin (h : gr_setup K e i o D) (a : Aligned L e z) :
    ∃ M, Slide L i M ∧ M o z := by
  have ni := gr_live h
  have pin : ∀ {z}, Origin L z → z=o := fun {_} => gr_pin h
  obtain ⟨ho,_,ax,_,_,_,_,_,_,_,A,s,oe⟩ := id h
  rcases ax z a with rfl|⟨M,N,m,ez⟩
  · refine ⟨Eq,⟨⟨fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩,?_⟩,?_⟩,rfl⟩
    · rintro _ _ _ _ _ _ rfl rfl
      exact Iff.rfl
    rintro _ _ rfl
    exact ident
  exact ⟨_,via_motion (linked_reverse m).parallel ni s,o,e,m.fixes ho pin,oe,ez⟩

theorem gr_slide (h : gr_setup K e i o D) (p : Same L i x y) :
    ∃ M, Slide L i M ∧ M x y := by
  have ni := gr_live h
  obtain ⟨ho,_,_,rot,_,_,_,low,_⟩ := id h
  obtain ⟨a,⟨U,u,xa⟩,aa⟩ := rot x
  obtain ⟨A,s,oa⟩ := gr_begin h aa
  obtain ⟨_,ob⟩ := u.1 o
  have oo : U o o := gr_pin h (((Transport.links u).origin ob).mp ho) ▸ ob
  have r := via_bridge (Transport.links u) s.toParallel
  have v : Generation.Parallel L (Reverse (Via U A)) :=
    ⟨r.onto,r.total,fun n l b => (r.compare n l b).symm⟩
  have xo : Reverse (Via U A) x o := ⟨o,a,oo,oa,xa⟩
  obtain ⟨b,yb⟩ := v.total y
  obtain ⟨_,m,ob⟩ := gr_begin h ((low _).mp ((v.compare ni xo yb).mp p))
  exact ⟨_,via_motion v ni m,o,b,xo,ob,yb⟩

theorem gr_total (h : gr_setup K e i o D) (x : X) : ∃ u, se_turn L D i x u := by
  obtain ⟨a,b,ab,aa,_,xb⟩ := gr_vertical h x
  obtain ⟨ho,ne,_,_,c,ei,oo,low,high,_⟩ := id h
  obtain ⟨z,xz⟩ := c.1 x
  obtain ⟨_,v,_,_,av,zv⟩ := gr_vertical h z
  obtain ⟨_,m,oa⟩ := gr_begin h aa
  obtain ⟨u,vu⟩ := m.total v
  obtain ⟨w,uw⟩ := c.1 u
  have au := (m.compare ne oa vu).mp ((high _).mpr av)
  exact ⟨u,⟨z,xz,link zv (m.along vu)⟩,w,uw,
    flip (link xb (c.bridge.same ei ab uw au))⟩

theorem gr_pair (h : gr_setup K e i o D)
    (nx : ¬ Origin L x) (ay : Aligned L x y) :
    y=o ∨ ∃ M N z, LinkedPair K M N ∧ M x z ∧ SameRow L z y := by
  obtain ⟨ho,_,ax,rot,_⟩ := id h
  obtain ⟨a,⟨U,c,xa⟩,aa⟩ := rot x
  obtain ⟨b,yb⟩ := c.1 y
  have pa := (ax a aa).resolve_left (fun eq => nx (((Transport.links c).origin xa).mpr (eq.symm ▸ ho)))
  have ab := four_aligned (Transport.links c) xa yb ay
  have eb : Aligned L e b := by
    obtain ⟨_,_,m,ea⟩ := pa
    exact total_on_axis m ea ab
  rcases ax b eb with eq|pb
  · exact .inl (gr_pin h (((Transport.links c).origin yb).mpr (eq.symm ▸ ho)))
  obtain ⟨M,N,m,v⟩ := total_orbit_transfer c xa yb pa pb
  exact .inr ⟨M,N,y,m,v,fun _ => Iff.rfl⟩

theorem gr_probes (h : gr_setup K e i o D) (ny : ¬ Origin L y)
    (test : ∀ M N z, LinkedPair K M N → M y z → (Links K x z ↔ Links K u z)) :
    Same L y x u := by
  intro a ra
  rcases gr_pair h ny ⟨a,ra,fun _ => Iff.rfl⟩ with eq|⟨M,N,z,m,yz,p⟩
  · subst a
    have ho := h.1
    exact ⟨fun q => (ho _ (links_swap q)).elim,fun q => (ho _ (links_swap q)).elim⟩
  have f (v : X) : Links K v a ↔ Links K v z :=
    ⟨fun q => links_swap ((p v).mpr (links_swap q)),fun q => links_swap ((p v).mp (links_swap q))⟩
  exact (f x).trans ((test M N z m yz).trans (f u).symm)

end

/-! ## StateExchangeProbes -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {K : X → X → X → Prop}
variable {e f o a b c h i m x y z w u v t : X}
open OrbitTest
open RayCycle Temperature
open NativeIncidencePlane (Same)
variable {D : X → X → Prop}
variable {M N : X → X → Prop}
local notation "L" => Links K

theorem se_commute (c : Coupled K D) (m : LinkedPair K M N)
    (xy : M x y) (xu : D x u) (yv : D y v) (uw : M u w) : SameRow L v w := by
  intro z
  obtain ⟨a,az⟩ := c.2.1 z
  have hit : Links K a y ↔ Links K z w :=
    (m.probe_row xy (fun _ => Iff.rfl)).symm.trans
      ((c.2.2 az xu _ _ m).trans (m.probe_row uw (fun _ => Iff.rfl)))
  exact (c.bridge.edge yv az).symm.trans
    ⟨fun h => links_swap (hit.mp (links_swap h)),fun h => links_swap (hit.mpr (links_swap h))⟩

theorem se_pair (h : se_setup K e i o D)
    (nx : ¬ Origin L x) (ay : Aligned L x y) :
    y=o ∨ ∃ M N z, LinkedPair K M N ∧ M x z ∧ SameRow L z y := by
  obtain ⟨ho,_,ax,rot,_⟩ := id h
  obtain ⟨a,U,c,xa,aa⟩ := rot x
  obtain ⟨b,yb⟩ := c.1 y
  have pa := (ax a aa).resolve_left (fun eq => nx ((c.bridge.origin xa).mpr (eq.symm ▸ ho)))
  have ab := four_aligned c.bridge xa yb ay
  have eb : Aligned L e b := by
    obtain ⟨_,_,m,ea⟩ := pa
    exact total_on_axis m ea ab
  rcases ax b eb with eq|pb
  · exact .inl (se_pin h ((c.bridge.origin yb).mpr (eq.symm ▸ ho)))
  obtain ⟨M,N,m,v⟩ := pair_then (pair_back pa) pb
  obtain ⟨z,xz⟩ := m.1.1 x
  exact .inr ⟨M,N,z,m,xz,fun r => (se_commute (cm_reverse c) m v xa yb xz r).symm⟩

theorem se_probes (h : se_setup K e i o D) (ny : ¬ Origin L y)
    (test : ∀ M N z, LinkedPair K M N → M y z → (Links K x z ↔ Links K u z)) :
    Same L y x u := by
  intro a ra
  rcases se_pair h ny ⟨a,ra,fun _ => Iff.rfl⟩ with eq|⟨M,N,z,m,yz,p⟩
  · subst a
    have ho := h.1
    exact ⟨fun q => (ho _ (links_swap q)).elim,fun q => (ho _ (links_swap q)).elim⟩
  have f (v : X) : Links K v a ↔ Links K v z :=
    ⟨fun q => links_swap ((p v).mpr (links_swap q)),fun q => links_swap ((p v).mp (links_swap q))⟩
  exact (f x).trans ((test M N z m yz).trans (f u).symm)

theorem se_follow (c : Coupled K D) (m : LinkedPair K M N) (ni : ¬ Origin L i)
    (tx : se_turn L D i x u) (xa : M x a) (ub : M u b) : se_turn L D i a b := by
  have step {x u a b} (p : ∃ w, D x w ∧ Same L i w u) (xa : M x a) (ub : M u b) :
      ∃ w, D a w ∧ Same L i w b := by
    obtain ⟨w,xw,wu⟩ := p
    obtain ⟨t,wt⟩ := m.1.1 w
    obtain ⟨z,az⟩ := c.1 a
    exact ⟨z,az,link (fun r _ => se_commute c m xa xw az wt r)
      ((m.parallel.compare ni wt ub).mp wu)⟩
  exact ⟨step tx.1 xa ub,step tx.2 ub xa⟩

end

/-! ## ReturnGrowTurnExchange -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {K : X → X → X → Prop}
variable {e o a b c d h i j k l m x y z w u v t : X}
open OrbitTest
open RayCycle Temperature
open NativeIncidencePlane (Same)
variable {D : X → X → Prop}
variable {M N : X → X → Prop}
local notation "L" => Links K

theorem gr_incline (h : gr_setup K e i o D) (pa : Partner K e a) (ya : Links K y a) :
    ∃ w, Same L y o w ∧ ¬ Same L i o w := by
  obtain ⟨ho,_,ax,rot,_,_,_,low,high,_⟩ := id h
  obtain ⟨r,⟨U,c,yr⟩,ar⟩ := rot y
  obtain ⟨w,wi⟩ := c.2.1 i
  obtain ⟨_,ov⟩ := c.1 o
  have oo : U o o := gr_pin h (((Transport.links c).origin ov).mp ho) ▸ ov
  have pr := (ax r ar).resolve_left (fun eq => ((Transport.links c).origin yr).mpr (eq.symm ▸ ho) a ya)
  have yw := (Transport.links c).flip.same yr oo wi ((cm_partner_same pr o i).mpr
    ((high i).mpr ⟨i,.inl rfl,fun _ => Iff.rfl⟩))
  refine ⟨w,yw,?_⟩
  intro zero
  have pw := (ax _ ((low _).mp zero)).resolve_left (fun eq =>
    gr_live h (((Transport.links c).origin wi).mp (eq.symm ▸ ho)))
  obtain ⟨M,N,m,wa⟩ := pair_then (pair_back pw) pa
  obtain ⟨t,ty⟩ := m.2.1.2.1 y
  have yt : Aligned L y t := (show Partner K y t from pair_back ⟨_,_,m.swap,ty⟩).aligned
  exact ho _ ((total_on_line yw yt).mpr ((m.link wa ty).mpr (links_swap ya)))

theorem gr_level (h : gr_setup K e i o D) (pa : Partner K e a) (ya : Links K y a)
    (b : X) (ab : Aligned L i b) : ∃ w, Same L y o w ∧ Same L i w b := by
  obtain ⟨ho,_,_,_,_,_,_,_,_,_⟩ := id h
  have ni := gr_live h
  obtain ⟨w,yw,nw⟩ := gr_incline h pa ya
  obtain ⟨_,z,_,_,az,wz⟩ := gr_vertical h w
  have nz : ¬ Origin L z := by
    intro hz
    have zz := gr_pin h hz
    subst z
    exact nw (flip wz)
  rcases gr_pair h ni az with ez|⟨A,B,l,p,il,lz⟩
  · exact (nz (ez.symm ▸ ho)).elim
  rcases gr_pair h ni ab with eb|⟨C,R,t,q,it,tb⟩
  · subst b
    exact ⟨o,ident,ident⟩
  have m := linked_join (linked_reverse p) q
  have lt : Chain (Reverse A) C l t := ⟨i,il,it⟩
  obtain ⟨v,wv⟩ := m.1.1 w
  have oo := m.fixes ho (fun hz => gr_pin h hz)
  exact ⟨v,(m.parallel.compare (fun hy => hy a ya) oo wv).mp yw,
    link ((m.parallel.compare ni wv lt).mp (link wz (fun r _ => (lz r).symm)))
      (fun r _ => tb r)⟩

theorem gr_read (h : gr_setup K e i o D) (pa : Partner K e a) (ya : Links K y a)
    (x : X) : ∃ z, Aligned L e z ∧ Same L y z x := by
  obtain ⟨_,_,_,_,_,_,_,low,_⟩ := id h
  obtain ⟨_,b,_,_,ab,xb⟩ := gr_vertical h x
  obtain ⟨w,yw,wb⟩ := gr_level h pa ya b ab
  obtain ⟨_,m,wx⟩ := gr_slide h (link wb (flip xb))
  obtain ⟨z,oz⟩ := m.total o
  exact ⟨z,(low z).mp (m.along oz),(m.compare (fun hy => hy a ya) oz wx).mp yw⟩

theorem gr_track (h : gr_setup K e i o D) (ty : se_turn L D i y v)
    (ab : D a b) (aa : Aligned L e a) : Links K a y ↔ Links K b v := by
  obtain ⟨_,_,_,_,c,ei,_⟩ := h
  obtain ⟨w,yw,wv⟩ := ty.1
  have eq := total_on_line wv (four_aligned c.bridge ei ab aa)
  exact (c.bridge.edge ab yw).trans
    ⟨fun hit => links_swap (eq.mp (links_swap hit)),fun hit => links_swap (eq.mpr (links_swap hit))⟩

theorem gr_relay (h : gr_setup K e i o D) (ty : se_turn L D i y v)
    (nv : ¬ Origin L v) (ab : D a b) (aa : Aligned L e a)
    (zt : D z t) (az : Aligned L e z) (zb : Same L y z b) : Same L v t a := by
  apply gr_probes h nv
  intro M N l m vl
  obtain ⟨r,yr⟩ := m.1.1 y
  have tr := se_follow h.2.2.2.2.1 m (gr_live h) ty yr vl
  exact (gr_track h tr zt az).symm.trans
    ((total_on_line zb (m.1.aligned yr)).trans
      (gr_track h (y:=l) (v:=r) ⟨tr.2,tr.1⟩ ab aa).symm)

theorem gr_push (h : gr_setup K e i o D)
    (joint : ∀ x y, Same L e x y → Same L i x y → SameRow L x y)
    (tx : se_turn L D i x u) (nv : ¬ Origin L v)
    (ab : D a b) (aa : Aligned L e a) (xb : Same L i x b)
    (m : Slide L i M) (bx : M b x) (zw : M z w)
    (zt : D z t) (wj : D w j) (ta : Same L v t a) : Same L v j u := by
  have ni := gr_live h
  obtain ⟨ho,ne,ax,_,c,ei,oo,low,high,_⟩ := h
  obtain ⟨⟨dx,xd,du⟩,dy,ud,dyx⟩ := tx
  obtain ⟨r,ra⟩ := c.2.1 a
  obtain ⟨s,rs⟩ := m.total r
  obtain ⟨p,sp⟩ := c.1 s
  obtain ⟨q,qu⟩ := c.2.1 u
  have br : Same L e b r := link (flip ((high b).mpr (four_aligned c.bridge ei ab aa)))
    (c.bridge.flip.same ei oo ra ((low a).mpr aa))
  have es := (m.compare ne bx rs).mp br
  have eq := c.bridge.flip.same ei xd qu du
  have aq : Same L e a u := c.bridge.flip.same ei ab ud (link (flip xb) (flip dyx))
  have isq : Same L i s q := by
    obtain ⟨l,il⟩ := c.1 i
    have al : Aligned L e l := (low _).mp (c.bridge.same ei oo il ((high _).mpr ⟨i,.inl rfl,fun _ => Iff.rfl⟩))
    have pl := (ax _ al).resolve_left (fun eq => ni ((c.bridge.origin il).mpr (eq.symm ▸ ho)))
    exact link (flip (m.along rs)) (c.bridge.flip.same il ra qu ((cm_partner_same pl _ _).mpr aq))
  have sq := joint s q (link (flip es) eq) isq
  have pu : SameRow L p u := by
    intro k
    obtain ⟨_,lk⟩ := c.2.1 k
    exact (c.bridge.edge sp lk).symm.trans ((sq _).trans (c.bridge.edge qu lk))
  have jp := ((via_bridge c.bridge.flip m.toParallel).compare nv
    ⟨z,w,zt,zw,wj⟩ ⟨r,s,ra,rs,sp⟩).mp ta
  exact link jp (fun k _ => pu k)

theorem gr_case (h : gr_setup K e i o D) (et : Links K e t) (pt : Partner K e t)
    (y : X) : Aligned L i y ∨ ∃ a, Partner K e a ∧ Links K y a := by
  obtain ⟨_,_,ax,_,_,_,_,_,high,ad,_⟩ := h
  obtain ⟨z,az,yz⟩ := ad y
  rcases ax z az with rfl|pz
  · exact .inl ((high _).mp (flip yz))
  obtain ⟨a,pa,za⟩ := lg_move et pt pz
  exact .inr ⟨a,pa,(total_on_line yz pa.aligned).mpr za⟩

theorem gr_edge (h : gr_setup K e i o D)
    (joint : ∀ x y, Same L e x y → Same L i x y → SameRow L x y)
    (et : Links K e t) (pt : Partner K e t)
    (tx : se_turn L D i x u) (ty : se_turn L D i y v) :
    Links K x y → Links K u v := by
  obtain ⟨_,_,_,_,c,ei,oo,low,high,_⟩ := id h
  rcases gr_case h et pt y with ay|⟨d,pd,yd⟩
  · obtain ⟨r,ry⟩ := c.2.1 y
    have ar := four_aligned c.bridge.flip ei ry ay
    obtain ⟨⟨l,yl,lv⟩,w,vw,wy⟩ := ty
    have ev := c.bridge.flip.same ei ry vw (flip wy)
    have iv := link (flip ((low r).mpr ar)) (link (c.bridge.same ei oo yl
      ((high y).mpr ay)) lv)
    have rv := joint r v ev iv
    exact fun hit => links_swap ((rv u).mp ((gr_track h (y:=u) (v:=x) ⟨tx.2,tx.1⟩ ry ar).mpr
      (links_swap hit)))
  obtain ⟨p,dp⟩ := c.1 d
  have nv : ¬ Origin L v := fun hv => hv p (links_swap
    ((gr_track h ty dp pd.aligned).mp (links_swap yd)))
  obtain ⟨a,b,ab,aa,_,xb⟩ := gr_vertical h x
  obtain ⟨z,az,zb⟩ := gr_read h pd yd b
  obtain ⟨l,zl⟩ := c.1 z
  have la := gr_relay h ty nv ab aa zl az zb
  obtain ⟨_,m,bx⟩ := gr_slide h (flip xb)
  obtain ⟨w,zw⟩ := m.total z
  obtain ⟨j,wj⟩ := c.1 w
  have wx := (m.compare (fun hy => hy d yd) zw bx).mp zb
  have aw := (low w).mp (link ((low z).mpr az) (m.along zw))
  have ju := gr_push h joint tx nv ab aa xb m bx zw zl wj la
  exact fun hit => (ju v (.inl rfl)).mp ((gr_track h ty wj aw).mp
    ((wx y (.inl rfl)).mpr hit))

theorem gr_coupled (h : gr_setup K e i o D)
    (joint : ∀ x y, Same L e x y → Same L i x y → SameRow L x y)
    (et : Links K e t) (pt : Partner K e t) :
    Coupled K (se_turn L D i) := by
  refine ⟨gr_total h,?_,?_⟩
  · intro x
    obtain ⟨u,tx⟩ := gr_total h x
    exact ⟨u,tx.2,tx.1⟩
  intro x y u v tx ty M N m
  obtain ⟨a,ya⟩ := m.1.1 y
  obtain ⟨b,vb⟩ := m.1.1 v
  have tab := se_follow h.2.2.2.2.1 m (gr_live h) ty ya vb
  exact (m.probe_row ya (fun _ => Iff.rfl)).trans (Iff.trans
    ⟨gr_edge h joint et pt tx tab,gr_edge h joint et pt ⟨tx.2,tx.1⟩ ⟨tab.2,tab.1⟩⟩
    (m.probe_row vb (fun _ => Iff.rfl)).symm)

theorem gr_swap (h : gr_setup K e i o D) :
    se_turn L D i e i ∧ se_turn L D i i e ∧
    ∀ a, Partner K e a → ¬ Links K i a := by
  obtain ⟨ho,_,_,_,c,ei,oo,low,high,_⟩ := h
  obtain ⟨j,ij⟩ := c.1 i
  have oi := (high i).mpr ⟨i,.inl rfl,fun _ => Iff.rfl⟩
  have je := link (flip (c.bridge.same ei oo ij oi)) ((low e).mpr
    ⟨e,.inl rfl,fun _ => Iff.rfl⟩)
  have z : se_turn L D i e i := ⟨⟨i,ei,ident⟩,j,ij,je⟩
  exact ⟨z,⟨z.2,z.1⟩,fun a pa ia => ho a ((total_on_line oi pa.aligned).mpr ia)⟩

end

/-! ## StateExchangeRail -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {K : X → X → X → Prop}
variable {e o a b c h i l m x y z w v t : X}
open OrbitTest
open RayCycle Temperature
open NativeIncidencePlane (Same)
variable {D : X → X → Prop}
variable {M N : X → X → Prop}
local notation "L" => Links K

/-- When y reads the horizontal axis, some point in the kernel
    of y has nonzero vertical reading. -/
theorem se_incline (h : se_setup K e i o D) (pa : Partner K e a) (ya : Links K y a) :
    ∃ w, Same L y o w ∧ ¬ Same L i o w := by
  obtain ⟨ho,_,ax,rot,_,_,_,low,high,_⟩ := id h
  obtain ⟨r,U,c,yr,ar⟩ := rot y
  obtain ⟨w,wi⟩ := c.2.1 i
  obtain ⟨_,ov⟩ := c.1 o
  have oo : U o o := se_pin h ((c.bridge.origin ov).mp ho) ▸ ov
  have pr := (ax r ar).resolve_left (fun eq => (c.bridge.origin yr).mpr (eq.symm ▸ ho) a ya)
  have yw := c.bridge.flip.same yr oo wi ((cm_partner_same pr o i).mpr
    ((high i).mpr ⟨i,.inl rfl,fun _ => Iff.rfl⟩))
  refine ⟨w,yw,?_⟩
  intro zero
  have pw := (ax _ ((low _).mp zero)).resolve_left (fun eq =>
    se_live h ((c.bridge.origin wi).mp (eq.symm ▸ ho)))
  obtain ⟨M,N,m,wa⟩ := pair_then (pair_back pw) pa
  obtain ⟨t,ty⟩ := m.2.1.2.1 y
  have yt : Aligned L y t := (show Partner K y t from pair_back ⟨_,_,m.swap,ty⟩).aligned
  exact ho _ ((total_on_line yw yt).mpr ((m.link wa ty).mpr (links_swap ya)))

/-- Rescale the point in the kernel to the desired vertical reading.
    This uses only the first step of a linked pair. -/
theorem se_level (h : se_setup K e i o D) (pa : Partner K e a) (ya : Links K y a)
    (b : X) (ab : Aligned L i b) : ∃ w, Same L y o w ∧ Same L i w b := by
  obtain ⟨ho,_,_,_,_,_,_,_,_,_⟩ := id h
  have ni := se_live h
  obtain ⟨w,yw,nw⟩ := se_incline h pa ya
  obtain ⟨_,z,_,_,az,wz⟩ := se_vertical h w
  have nz : ¬ Origin L z := by
    intro hz
    have zz := se_pin h hz
    subst z
    exact nw (flip wz)
  rcases se_pair h ni az with ez|⟨A,B,l,p,il,lz⟩
  · exact (nz (ez.symm ▸ ho)).elim
  rcases se_pair h ni ab with eb|⟨C,R,t,q,it,tb⟩
  · subst b
    exact ⟨o,ident,ident⟩
  have m := linked_join (linked_reverse p) q
  have lt : Chain (Reverse A) C l t := ⟨i,il,it⟩
  obtain ⟨v,wv⟩ := m.1.1 w
  have oo := m.fixes ho (fun hz => se_pin h hz)
  exact ⟨v,(m.parallel.compare (fun hy => hy a ya) oo wv).mp yw,
    link ((m.parallel.compare ni wv lt).mp (link wz (fun r _ => (lz r).symm)))
      (fun r _ => tb r)⟩

/-- Every reading against a probe meeting the first axis can be
    realized on that same axis, without an exchange hypothesis. -/
theorem se_read (h : se_setup K e i o D) (pa : Partner K e a) (ya : Links K y a)
    (x : X) : ∃ z, Aligned L e z ∧ Same L y z x := by
  obtain ⟨_,_,_,_,_,_,_,low,_⟩ := id h
  obtain ⟨_,b,_,_,ab,xb⟩ := se_vertical h x
  obtain ⟨w,yw,wb⟩ := se_level h pa ya b ab
  obtain ⟨_,m,wx⟩ := se_slide h (link wb (flip xb))
  obtain ⟨z,oz⟩ := m.total o
  exact ⟨z,(low z).mp (m.along oz),(m.compare (fun hy => hy a ya) oz wx).mp yw⟩

end

/-! ## StateExchangeRelay -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {K : X → X → X → Prop}
variable {e o a b c h i j k l m x y z w u v t : X}
open OrbitTest
open RayCycle Temperature
open NativeIncidencePlane (Same)
variable {D : X → X → Prop}
variable {M N : X → X → Prop}
local notation "L" => Links K

theorem se_track (h : se_setup K e i o D) (ty : se_turn L D i y v)
    (ab : D a b) (aa : Aligned L e a) : Links K a y ↔ Links K b v := by
  obtain ⟨_,_,_,_,c,ei,_⟩ := h
  obtain ⟨w,yw,wv⟩ := ty.1
  have eq := total_on_line wv (four_aligned c.bridge ei ab aa)
  exact (c.bridge.edge ab yw).trans
    ⟨fun hit => links_swap (eq.mp (links_swap hit)),fun hit => links_swap (eq.mpr (links_swap hit))⟩

/-- Equivalent readings of perpendicular components remain equivalent
    after exchanging them. Test every scaled copy of the probe. -/
theorem se_relay (h : se_setup K e i o D) (ty : se_turn L D i y v)
    (nv : ¬ Origin L v) (ab : D a b) (aa : Aligned L e a)
    (zt : D z t) (az : Aligned L e z) (zb : Same L y z b) : Same L v t a := by
  apply se_probes h nv
  intro M N l m vl
  obtain ⟨r,yr⟩ := m.1.1 y
  have tr := se_follow h.2.2.2.2.1 m (se_live h) ty yr vl
  exact (se_track h tr zt az).symm.trans
    ((total_on_line zb (m.1.aligned yr)).trans
      (se_track h (y:=l) (v:=r) ⟨tr.2,tr.1⟩ ab aa).symm)

/-- Applying a horizontal slide before the forward transformation
    has exactly the two readings of the transposed slide. -/
theorem se_push (h : se_setup K e i o D)
    (joint : ∀ x y, Same L e x y → Same L i x y → SameRow L x y)
    (tx : se_turn L D i x u) (nv : ¬ Origin L v)
    (ab : D a b) (aa : Aligned L e a) (xb : Same L i x b)
    (m : Slide L i M) (bx : M b x) (zw : M z w)
    (zt : D z t) (wj : D w j) (ta : Same L v t a) : Same L v j u := by
  have ni := se_live h
  obtain ⟨ho,ne,ax,_,c,ei,oo,low,high,_⟩ := h
  obtain ⟨⟨dx,xd,du⟩,dy,ud,dyx⟩ := tx
  obtain ⟨r,ra⟩ := c.2.1 a
  obtain ⟨s,rs⟩ := m.total r
  obtain ⟨p,sp⟩ := c.1 s
  obtain ⟨q,qu⟩ := c.2.1 u
  have br : Same L e b r := link (flip ((high b).mpr (four_aligned c.bridge ei ab aa)))
    (c.bridge.flip.same ei oo ra ((low a).mpr aa))
  have es := (m.compare ne bx rs).mp br
  have eq := c.bridge.flip.same ei xd qu du
  have aq : Same L e a u := c.bridge.flip.same ei ab ud (link (flip xb) (flip dyx))
  have isq : Same L i s q := by
    obtain ⟨l,il⟩ := c.1 i
    have al : Aligned L e l := (low _).mp (c.bridge.same ei oo il ((high _).mpr ⟨i,.inl rfl,fun _ => Iff.rfl⟩))
    have pl := (ax _ al).resolve_left (fun eq => ni ((c.bridge.origin il).mpr (eq.symm ▸ ho)))
    exact link (flip (m.along rs)) (c.bridge.flip.same il ra qu ((cm_partner_same pl _ _).mpr aq))
  have sq := joint s q (link (flip es) eq) isq
  have pu : SameRow L p u := by
    intro k
    obtain ⟨_,lk⟩ := c.2.1 k
    exact (c.bridge.edge sp lk).symm.trans ((sq _).trans (c.bridge.edge qu lk))
  have jp := ((via_bridge c.bridge.flip m.toParallel).compare nv
    ⟨z,w,zt,zw,wj⟩ ⟨r,s,ra,rs,sp⟩).mp ta
  exact link jp (fun k _ => pu k)

end

/-! ## StateExchangeEdge -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {K : X → X → X → Prop}
variable {e o a b c d h i j l m x y z w u v t : X}
open OrbitTest
open RayCycle Temperature
open NativeIncidencePlane (Same)
variable {D : X → X → Prop}
variable {M N : X → X → Prop}
local notation "L" => Links K

theorem se_case (h : se_setup K e i o D) (et : Links K e t) (pt : Partner K e t)
    (y : X) : Aligned L i y ∨ ∃ a, Partner K e a ∧ Links K y a := by
  obtain ⟨_,_,ax,_,_,_,_,_,high,ad,_⟩ := h
  obtain ⟨z,az,yz⟩ := ad y
  rcases ax z az with rfl|pz
  · exact .inl ((high _).mp (flip yz))
  obtain ⟨a,pa,za⟩ := lg_move et pt pz
  exact .inr ⟨a,pa,(total_on_line yz pa.aligned).mpr za⟩

theorem se_edge (h : se_setup K e i o D)
    (joint : ∀ x y, Same L e x y → Same L i x y → SameRow L x y)
    (et : Links K e t) (pt : Partner K e t)
    (tx : se_turn L D i x u) (ty : se_turn L D i y v) :
    Links K x y → Links K u v := by
  obtain ⟨_,_,_,_,c,ei,oo,low,high,_⟩ := id h
  rcases se_case h et pt y with ay|⟨d,pd,yd⟩
  · obtain ⟨r,ry⟩ := c.2.1 y
    have ar := four_aligned c.bridge.flip ei ry ay
    obtain ⟨⟨l,yl,lv⟩,w,vw,wy⟩ := ty
    have ev := c.bridge.flip.same ei ry vw (flip wy)
    have iv := link (flip ((low r).mpr ar)) (link (c.bridge.same ei oo yl
      ((high y).mpr ay)) lv)
    have rv := joint r v ev iv
    exact fun hit => links_swap ((rv u).mp ((se_track h (y:=u) (v:=x) ⟨tx.2,tx.1⟩ ry ar).mpr
      (links_swap hit)))
  obtain ⟨p,dp⟩ := c.1 d
  have nv : ¬ Origin L v := fun hv => hv p (links_swap
    ((se_track h ty dp pd.aligned).mp (links_swap yd)))
  obtain ⟨a,b,ab,aa,_,xb⟩ := se_vertical h x
  obtain ⟨z,az,zb⟩ := se_read h pd yd b
  obtain ⟨l,zl⟩ := c.1 z
  have la := se_relay h ty nv ab aa zl az zb
  obtain ⟨_,m,bx⟩ := se_slide h (flip xb)
  obtain ⟨w,zw⟩ := m.total z
  obtain ⟨j,wj⟩ := c.1 w
  have wx := (m.compare (fun hy => hy d yd) zw bx).mp zb
  have aw := (low w).mp (link ((low z).mpr az) (m.along zw))
  have ju := se_push h joint tx nv ab aa xb m bx zw zl wj la
  exact fun hit => (ju v (.inl rfl)).mp ((se_track h ty wj aw).mp
    ((wx y (.inl rfl)).mpr hit))

/-- The component exchange preserves the full family of linked probes. -/
theorem se_coupled (h : se_setup K e i o D)
    (joint : ∀ x y, Same L e x y → Same L i x y → SameRow L x y)
    (et : Links K e t) (pt : Partner K e t) :
    Coupled K (se_turn L D i) := by
  refine ⟨se_total h,?_,?_⟩
  · intro x
    obtain ⟨u,tx⟩ := se_total h x
    exact ⟨u,tx.2,tx.1⟩
  intro x y u v tx ty M N m
  obtain ⟨a,ya⟩ := m.1.1 y
  obtain ⟨b,vb⟩ := m.1.1 v
  have tab := se_follow h.2.2.2.2.1 m (se_live h) ty ya vb
  exact (m.probe_row ya (fun _ => Iff.rfl)).trans (Iff.trans
    ⟨se_edge h joint et pt tx tab,se_edge h joint et pt ⟨tx.2,tx.1⟩ ⟨tab.2,tab.1⟩⟩
    (m.probe_row vb (fun _ => Iff.rfl)).symm)

end

/-! ## StateExchangeReturn -/
section
variable {X : Type} {K : X → X → X → Prop}
variable {e o a c h i j z : X}
open OrbitTest
open RayCycle Temperature
variable {D : X → X → Prop}
local notation "L" => Links K

/-- Neither image of the constructed exchange requires normalization
    by a scalar root. On the two axes its readings are prescribed by
    a motion and the inverse motion, respectively. -/
theorem se_swap (h : se_setup K e i o D) :
    se_turn L D i e i ∧ se_turn L D i i e ∧
    ∀ a, Partner K e a → ¬ Links K i a := by
  obtain ⟨ho,_,_,_,c,ei,oo,low,high,_⟩ := h
  obtain ⟨j,ij⟩ := c.1 i
  have oi := (high i).mpr ⟨i,.inl rfl,fun _ => Iff.rfl⟩
  have je := link (flip (c.bridge.same ei oo ij oi)) ((low e).mpr
    ⟨e,.inl rfl,fun _ => Iff.rfl⟩)
  have z : se_turn L D i e i := ⟨⟨i,ei,ident⟩,j,ij,je⟩
  exact ⟨z,⟨z.2,z.1⟩,fun a pa ia => ho a ((total_on_line oi pa.aligned).mpr ia)⟩

end

/-! ## SymmetryTrackDetect -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {K : X → X → X → Prop}
variable {e f o b c d h k m x y z u t : X}
open OrbitTest
open RayCycle Temperature
open NativeIncidencePlane (Same)
variable {D : X → X → Prop}
variable {M N : X → X → Prop}
local notation "L" => Links K

/-- A single contact on the first direction can be carried to
    every other occupied point of that direction. -/
theorem sx_hits (pt : Partner K e t) (et : L e t) (px : Partner K e x) :
    ∃ u, Partner K e u ∧ L x u := by
  obtain ⟨M,N,m,ex⟩ := px
  obtain ⟨u,tu⟩ := m.2.1.1 t
  exact ⟨u,pair_then pt ⟨_,_,m.swap,tu⟩,(m.link ex tu).mp et⟩

theorem sx_detect (ho : Origin L o) (ne : ¬ Origin L e) (ax : AxisOrbit K e o)
    (pt : Partner K e t) (et : L e t)
    (rot : RawOrient K e) (reach : sx_reach L e f) : Detects L e f := by
  intro x off
  rcases reach x with ⟨z,rz,xz⟩|al
  · exact (off z (.inl rz) xz).elim
  have same : Same L f o x :=
    fun z rz => ⟨fun h => (ho z h).elim,fun h => (off z (.inr rz) h).elim⟩
  obtain ⟨b,D,m,fb,ab⟩ := rot f
  have d := m.bridge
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

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

/-! ## NativeTotalCalibrate -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation
open NativeIncidencePlane (Origin)
open AreaLaw
open NativeIncidencePlane (Same)
variable {X : Type}
variable {e x o a r t v m : X}
variable {K : X → X → X → Prop}
variable {M N : X → X → Prop} {h : X}

theorem axis_unit (_ne : ¬ Origin (Links K) e) (ho : Origin (Links K) o)
    (r : AxisOrbit K e o) (h : SymmetryPairing K e x e a) : Same (Links K) e a x := by
  intro t rt
  rcases r.1 t ⟨t,rt,fun _ => Iff.rfl⟩ with eq|⟨M,N,m,mt⟩
  · subst t
    exact ⟨fun v => (ho _ (links_swap v)).elim,fun v => (ho _ (links_swap v)).elim⟩
  exact (h.2 M N t t m mt mt).symm

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

/-! ## BinaryReturnFrame -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation AreaLaw
open NativeIncidencePlane (Origin)
variable {X : Type} {K : X → X → X → Prop}
variable {e f o a b c h i j k m x y z w t : X}
open OrbitTest
open RayCycle Temperature
open NativeIncidencePlane (Same)
variable {D : X → X → Prop}
local notation "L" => Links K

theorem br_orient (g : br_base K e f o)
    (sweep : RawOrient K e) : Orient K e := by
  intro x
  obtain ⟨y,U,j,xy,a⟩ := sweep x
  exact ⟨y,⟨U,g.2.1 _ j,xy⟩,a⟩

/-- A move taking the transverse mark into the first pencil
    also supplies a move back. Its second image is forced by
    silence on the perpendicular pencil. -/
theorem br_exchange (g : br_base K e f o)
    (ne : ¬ Origin L e) (ho : Origin L o) (ax : AxisOrbit K e o)
    (joint : rl_detect L e f) (rot : RawOrient K e) :
    ∃ i D, Partner K f i ∧ se_setup K e i o D := by
  have cov := ax.1
  have ad := g.1
  obtain ⟨_,sl,oe⟩ := g.2.2
  have nf := fun (h : Origin L f) => ne (fun t q => ho t
    ((sl.along oe t (.inr (fun ⟨z,r,_⟩ => h z r))).mpr q))
  obtain ⟨b,U,n,fb,ab⟩ := rot f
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

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation

/-! ## NativeTotalLines -/
section
open NativeIncidencePlane (Origin)
open AreaLaw
open NativeIncidencePlane (Same)
variable {X : Type}
variable {e f g i j k x y z o a b c r t u v l d m : X}
variable {K : X → X → X → Prop}
variable {M D : X → X → Prop} {h : X}

theorem Trial.move (p : Trial K e f o) (ne : ¬ Origin (Links K) e)
    (nx : ¬ Origin (Links K) x) (a : Aligned (Links K) x y) :
    y=o ∨ Partner K x y := by
  obtain ⟨i,⟨_,t,u⟩,r⟩ := p.2.2.2.1 x
  have d := Transport.links t
  have g := p.2.2.1
  have ni : ¬ Origin (Links K) i := fun z => nx ((d.origin u).mpr z)
  obtain ⟨j,v⟩ := t.1 y
  rcases g.1 i r with h|⟨_,_,m,b⟩
  · exact (ni (h.symm ▸ p.2.1)).elim
  have l := total_on_axis m b (four_aligned d u v a)
  rcases g.1 j l with h|k
  · exact .inl (g.pin ne ((d.origin v).mpr (h.symm ▸ p.2.1)))
  exact .inr (total_orbit_transfer t u v ⟨_,_,m,b⟩ k)

theorem Trial.exchange (p : Trial K e f o) (ne : ¬ Origin (Links K) e)
    (lo : Same (Links K) f o e)
    (joint : ∀ x y, Same (Links K) e x y → Same (Links K) f x y → SameRow (Links K) x y) :
    ExchangeAxes (Links K) e f := by
  obtain ⟨_,t,ef,fe,stable⟩ := p.2.2.2.2
  have d := Transport.links t
  refine ⟨_,saturate_bridge (fun h => links_swap h) d,⟨_,ef,fun _ => Iff.rfl⟩,
    ⟨_,fe,fun _ => Iff.rfl⟩,?_⟩
  intro k x c rx
  obtain ⟨j,kj⟩ := d.left k
  have cj := d.corner ef fe kj c
  have row := joint k j (link (flip c.1) cj.2) (link (flip c.2) cj.1)
  have nk : ¬ Origin (Links K) k := by
    intro z
    have eq : Same (Links K) e k o := fun y _ =>
      ⟨fun h => (z y h).elim,fun h => (p.2.1 y h).elim⟩
    have r := joint e o (link c.1 eq) (flip lo)
    exact ne fun y h => p.2.1 y ((r y).mp h)
  obtain ⟨y,xy⟩ := t.1 x
  refine ⟨y,xy,?_⟩
  rcases p.move ne nk (y:=x) ⟨_,rx,fun _ => Iff.rfl⟩ with h|v
  · subst x
    have r := p.2.2.1.pin ne ((d.origin xy).mp p.2.1)
    exact r.symm ▸ (show SameRow (Links K) o o from fun _ => Iff.rfl)
  exact fun z => (stable k j x y nk kj row v xy z).symm

theorem Trial.sweep (p : Trial K e f o) (ne : ¬ Origin (Links K) e)
    (m : Slide (Links K) f M) (me : M o e) (x : X) :
    ∃ D y, Bridge (Links K) (Links K) D ∧ D x y ∧ Same (Links K) f o y := by
  obtain ⟨_,⟨_,t,xy⟩,v⟩ := p.2.2.2.1 x
  obtain ⟨_,r,l⟩ := v
  exact ⟨_,_,Transport.links t,xy,link ((p.2.2.1.column ne p.2.1).low p.2.1 m me r) (fun t _ => l t)⟩

end

/-! ## NativeTotalSite -/
section
open NativeIncidencePlane (Origin)
open AreaLaw
open NativeIncidencePlane (Same)
variable {X : Type}
variable {e f g k x y w o a b c r t u v m : X}
variable {K : X → X → X → Prop}
variable {M : X → X → Prop} {h : X}

theorem Trial.site (p : Trial K e f o) (ne : ¬ Origin (Links K) e)
    (thin : Thin (Links K)) (joint : ∀ x y, Same (Links K) e x y → Same (Links K) f x y →
      SameRow (Links K) x y) (m : Slide (Links K) f M) (me : M o e)
    (total : ∀ x, Address K e x) : WeakSite (Links K) e f o := by
  have ho := p.2.1
  have g := p.2.2.1
  have c := g.column ne ho
  have zero (x : X) (a : Same (Links K) f o x) (b : Same (Links K) e o x) : x=o :=
    c.anchor ho (joint x o (flip b) (flip a))
  refine ⟨ho,fun _ => links_swap,thin,p.exchange ne (m.along me) joint,fun {_} => zero _,
    c.unit,?_,fun x _ => p.sweep ne m me x⟩
  intro x
  obtain ⟨a,h⟩ := total x
  have r := axis_unit ne ho g h
  refine ⟨a,r,fun rx => c.identify ho (fun _ _ => links_swap) zero m me rx h.1 r,?_⟩
  rcases g.1 a ⟨_,h.1,fun _ => Iff.rfl⟩ with k|⟨_,_,v,t⟩
  · exact .inl k
  have fix := v.fixes ho (fun w => g.pin ne w)
  exact .inr ⟨_,v.parallel,fix,t,fun b u => ((c a h.1).2 b).mp (.inr ⟨_,v.parallel,fix,t,u⟩)⟩

end

/-! ## NativeTranslationTest -/
section
open NativeIncidencePlane (Origin)
open AreaLaw
open NativeIncidencePlane (Same)
variable {X : Type} {Q : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}
variable {n q : X}
variable {M D : X → X → Prop}

structure RespectsPencils (Q D : X → X → Prop) : Prop where
  total : ∀ x, ∃ y, D x y
  keep : ∀ {k x y u v}, ¬ Origin Q k → Same Q k x y → D x u → D y v → Same Q k u v

def FixedRows (Q : X → X → Prop) (o k : X) (D : X → X → Prop) :=
  ∀ ⦃x y⦄, ImagePoint Q k o x → D x y → SameRow Q x y

def PreservesReading (Q M D : X → X → Prop) (k : X) :=
  ∀ ⦃x y u v⦄, D x y → M x u → M y v → Same Q k u v

variable (d : MotionCore Q e f o) (g₀ : Gap Q f o)
include d g₀

theorem supply_reading (nx : ¬ Same Q e o x) (y : X) :
    ∃ z, ImagePoint Q x o z ∧ Same Q e z y := by
  obtain ⟨a,ia,ax,_⟩ := d.read x
  obtain ⟨b,ib,by',_⟩ := d.read y
  rcases ib with rfl|⟨_,l,lo,lb⟩
  · exact ⟨_,.inl rfl,by'⟩
  rcases ia with rfl|⟨_,m,mo,ma⟩
  · exact (nx ax).elim
  have w := chain_parallel (parallel_reverse m) l
  obtain ⟨z,g⟩ := w.total x
  exact ⟨z,.inr ⟨_,w,⟨o,mo,lo⟩,g⟩,
    link ((w.compare (d.gap_unit g₀) g ⟨e,ma,lb⟩).mp (flip ax)) by'⟩

theorem preserve_first (h : RespectsPencils Q D) (m : Bridge Q Q M) (ma : M a b)
    (nb : ¬ Same Q e o b) (l : FixedRows Q o a D) : PreservesReading Q M D e := by
  intro x y u v r mx my
  obtain ⟨p,i,s⟩ := supply_reading d g₀ nb u
  obtain ⟨w,mw⟩ := m.right p
  have j := image_under m.flip ma (d.bridge_origin m.flip) mw i (fun _ => d.pin_origin) d.origin
  obtain ⟨z,dz⟩ := h.total w
  obtain ⟨t,mz⟩ := m.left z
  obtain ⟨k,mk⟩ := m.right e
  have nk : ¬ Origin Q k := fun ho => d.gap_unit g₀ ((m.origin mk).mp ho)
  have q := m.same mk mz my (h.keep nk (m.flip.same mk mw mx s) dz r)
  exact link (flip s) (link (m.same mk mw mz (fun t _ => l j dz t)) q)

theorem preserve_second (h : RespectsPencils Q D) (m : Bridge Q Q M) (ma : M a b)
    (nb : ¬ Same Q f o b) (l : FixedRows Q o a D) : PreservesReading Q M D f := by
  intro x y u v r mx my
  obtain ⟨_,n,_,fe,_⟩ := d.exchange
  obtain ⟨c,nc⟩ := n.left b
  obtain ⟨i,ni⟩ := n.left u
  obtain ⟨j,nj⟩ := n.left v
  have nc' : ¬ Same Q e o c := fun z => nb (n.flip.same fe (d.bridge_origin n.flip) nc z)
  have g := preserve_first d g₀ h (bridge_chain m n) ⟨_,ma,nc⟩ nc' l
  exact n.flip.same fe ni nj (g r ⟨_,mx,ni⟩ ⟨_,my,nj⟩)

end

/-! ## NativeTranslationAxis -/
section
open AreaLaw
variable {X : Type} {Q : X → X → Prop}
variable {e f i x y o a r s t u v : X}
variable {M D : X → X → Prop}
variable (d : MotionCore Q e f o) (g₀ : Gap Q f o)
include d g₀

theorem axis_pull (m : Bridge Q Q M) (r : PreservesReading Q M D e)
    (s : PreservesReading Q M D f) (ma : M a e) : FixedRows Q o a D := by
  intro x y i t
  obtain ⟨u,mu⟩ := m.left x
  obtain ⟨v,mv⟩ := m.left y
  have iu := image_under m ma (d.bridge_origin m) mu i (fun _ => d.pin_origin) d.origin
  have iv := (d.gap_low g₀ v).mpr (link ((d.gap_low g₀ u).mp iu) (s t mu mv))
  obtain rfl := d.gap_unique g₀ iu iv (r t mu mv)
  exact m.flip.same_row mu mv

end

/-! ## NativeTranslationCancel -/
section
open AreaLaw
open NativeIncidencePlane (Same)
variable {X : Type} {Q : X → X → Prop}
variable {e f g i j x y z w o a b c t u v : X}
variable {n : X}
variable {M N D : X → X → Prop}

structure AlongPencil (Q : X → X → Prop) (f : X) (D : X → X → Prop) : Prop
    extends RespectsPencils Q D where
  stays : ∀ {x y}, D x y → Same Q f x y

theorem AlongPencil.compose (h : AlongPencil Q f M) (g : AlongPencil Q f N) :
    AlongPencil Q f (fun x y => ∃ z, M x z ∧ N z y) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x
    obtain ⟨z,m⟩ := h.total x
    obtain ⟨y,n⟩ := g.total z
    exact ⟨y,z,m,n⟩
  · rintro _ _ _ _ _ nk t ⟨_,a,b⟩ ⟨_,c,d⟩
    exact g.keep nk (h.keep nk t a c) b d
  rintro _ _ ⟨_,a,b⟩
  exact link (h.stays a) (g.stays b)

variable (d : MotionCore Q e f o) (g₀ : Gap Q f o)
include d g₀

theorem along_fixed (h : AlongPencil Q f D) (v : D o o) : FixedRows Q o f D := by
  obtain ⟨_,m,ef,fe,_⟩ := d.exchange
  intro x y ix t
  obtain ⟨u,mx⟩ := m.left x
  obtain ⟨w,my⟩ := m.left y
  have i := image_under m fe (d.bridge_origin m) mx ix (fun _ => d.pin_origin) d.origin
  have x0 := m.flip.same ef (d.bridge_origin m.flip) mx ((d.gap_low g₀ u).mp i)
  have y0 := h.keep (d.gap_unit g₀) x0 v t
  have j := (d.gap_low g₀ w).mpr (m.same ef (d.bridge_origin m) my y0)
  obtain rfl := d.gap_unique g₀ i j (m.same fe mx my (h.stays t))
  exact m.flip.same_row mx my

end

/-! ## NativeTranslationAddition -/
section
open AreaLaw
variable {X : Type} {Q : X → X → Prop}
variable {k x y v : X}
variable {n : X}
variable {M : X → X → Prop}

theorem slide_relation (h : Slide Q k M) : AlongPencil Q k M :=
  ⟨⟨h.total,fun n v x y => (h.compare n x y).mp v⟩,h.along⟩

end

/-! ## NativeTranslationTilt -/
section
open NativeIncidencePlane (Origin)
open AreaLaw
open NativeIncidencePlane (Same)
variable {X : Type} {Q : X → X → Prop}
variable {e f g x y z o a b r l : X}
variable {n q : X}
variable {M : X → X → Prop}
variable (d : MotionCore Q e f o) (g₀ : Gap Q f o)
include d g₀

theorem tilt_corner (r : SkewPoint Q e f o x) :
    ∃ M y, Bridge Q Q M ∧ M f y ∧ SkewPoint Q e f o y := by
  obtain ⟨_,a,m,mx,ia,_⟩ := d.orbits x
  have na : ¬ Origin Q a := by
    intro z
    exact r.1 ((d.pin_origin ((m.origin mx).mpr z)).symm ▸ (ident : Same Q e o o))
  obtain ⟨y,my⟩ := m.right e
  obtain ⟨_,n,no',ne⟩ := image_pair na (d.gap_unit g₀) d.origin ia (image_self Q e o)
  have l := transport_parallel m.flip n
  have g := d.bridge_origin m
  obtain ⟨_,b,_,fe,_⟩ := d.exchange
  refine ⟨_,y,bridge_chain b m.flip,⟨e,fe,my⟩,?_,?_⟩
  · exact fun h => r.1 ((l.compare (d.gap_unit g₀) ⟨o,o,g,no',g⟩ ⟨a,e,mx,ne,my⟩).mpr h)
  exact fun h => r.2 ((l.compare (d.gap_high g₀) ⟨o,o,g,no',g⟩ ⟨a,e,mx,ne,my⟩).mpr h)

theorem tilt_source (m : Bridge Q Q M) (mf : M f x) (r : SkewPoint Q e f o x)
    (y' : M y e) : ¬ Same Q e o y := by
  intro q
  have iy := vertical_image d g₀ q
  have ny : ¬ Origin Q y := fun h => d.gap_unit g₀ ((m.origin y').mp h)
  obtain ⟨_,n,no',fy⟩ := image_pair (d.gap_high g₀) ny d.origin (image_self Q f o) iy
  have l := transport_parallel m n
  have g := d.bridge_origin m
  exact r.2 ((l.compare (d.gap_high g₀) ⟨o,o,g,no',g⟩ ⟨f,y,mf,fy,y'⟩).mpr (d.gap_axis g₀))

end

/-! ## NativeTranslationWeak -/
section
open NativeIncidencePlane (Origin)
open AreaLaw
variable {X : Type} {Q : X → X → Prop}
variable {e f g i x w o a b c r s t u l : X}
variable {n : X}
variable {M N : X → X → Prop}

def PivotMove (Q : X → X → Prop) (e f o a : X) (M : X → X → Prop) :=
  AlongPencil Q f M ∧ M e o ∧ M o a ∧ ¬ Origin Q a

theorem along_via (n : Generation.Parallel Q N) (nf : ¬ Origin Q f)
    (m : AlongPencil Q f M) : AlongPencil Q f (Via N M) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x
    obtain ⟨a,v⟩ := n.total x
    obtain ⟨b,u⟩ := m.total a
    obtain ⟨_,w⟩ := n.onto b
    exact ⟨_,_,_,v,u,w⟩
  · rintro _ _ _ _ _ nk s ⟨_,_,l,r,t⟩ ⟨_,_,a,b,c⟩
    exact (n.compare nk t c).mpr (m.keep nk ((n.compare nk l a).mp s) r b)
  rintro _ _ ⟨_,_,l,r,t⟩
  exact (n.compare nf l t).mpr (m.stays r)

variable (d : MotionCore Q e f o) (v : PivotMove Q e f o a M)
include d v

omit d in
theorem PivotMove.gap : Gap Q f o := ⟨a,v.2.2.2,v.1.stays v.2.2.1⟩

theorem PivotMove.wings :
    (∃ N, AlongPencil Q f N ∧ N o e) ∧ (∃ N, AlongPencil Q f N ∧ N a o) := by
  have g : Gap Q f o := ⟨a,v.2.2.2,v.1.stays v.2.2.1⟩
  have i := (d.gap_low g a).mpr (v.1.stays v.2.2.1)
  obtain ⟨_,n,no',na⟩ := image_pair (d.gap_unit g) v.2.2.2 d.origin (image_self Q e o) i
  exact ⟨⟨_,along_via n (d.gap_high g) v.1,o,a,no',v.2.2.1,na⟩,
    ⟨_,along_via (parallel_reverse n) (d.gap_high g) v.1,e,o,na,v.2.1,no'⟩⟩

theorem PivotMove.skew : ∃ x, SkewPoint Q e f o x := by
  have g : Gap Q f o := ⟨a,v.2.2.2,v.1.stays v.2.2.1⟩
  obtain ⟨x,t⟩ := v.1.total f
  have l := v.1.keep (d.gap_unit g) (vertical_zero d g) v.2.2.1 t
  refine ⟨x,fun s => v.2.2.2 ?_,fun b => upright_live d g (link b (flip (v.1.stays t)))⟩
  have i := (d.gap_low g a).mpr (v.1.stays v.2.2.1)
  exact (d.gap_unique g (.inl rfl) i (link s (flip l))) ▸ d.origin

end

/-! ## NativeTranslationRound -/
section
open NativeIncidencePlane (Origin Radial)
open AreaLaw
open NativeIncidencePlane (Same)
variable {X : Type} {Q : X → X → Prop}
variable {e f g i j k x y z w o a b r s t u v l : X}
variable {n : X}
variable {M N D : X → X → Prop}
variable (d : MotionCore Q e f o) (m : PivotMove Q e f o a M)
include d m

theorem PivotMove.axis_rows (h : AlongPencil Q f D) (v : D o o) : FixedRows Q o e D := by
  have g := m.gap
  have t := h.toRespectsPencils
  have l := along_fixed d g h v
  obtain ⟨_,z⟩ := m.skew d
  obtain ⟨_,_,b,bf,r⟩ := tilt_corner d g z
  obtain ⟨x,bx⟩ := b.right e
  have w := axis_pull d g b (preserve_first d g t b bf r.1 l) (preserve_second d g t b bf r.2 l) bx
  have i : Bridge Q Q Eq := ⟨fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩,by
    rintro _ _ _ _ rfl rfl; exact Iff.rfl⟩
  exact axis_pull d g i (preserve_first d g t i rfl (tilt_source d g b bf r bx) w)
    (preserve_second d g t i rfl (upright_live d g) l) rfl

theorem PivotMove.observed (h : AlongPencil Q f D) (v : D o o) (b : Bridge Q Q N) :
    PreservesReading Q N D e := by
  obtain ⟨_,ne⟩ := b.left e
  obtain ⟨_,nf⟩ := b.left f
  rcases bridge_visible d m.gap b ne nf with r|s
  · exact preserve_first d m.gap h.toRespectsPencils b ne r (m.axis_rows d h v)
  exact preserve_first d m.gap h.toRespectsPencils b nf s (along_fixed d m.gap h v)

theorem PivotMove.back (mx : M x u) (my : M y w) (s : Same Q e u w) : Same Q e x y := by
  obtain ⟨_,n,na⟩ := (m.wings d).2
  have i : Bridge Q Q Eq := ⟨fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩,by
    rintro _ _ _ _ rfl rfl; exact Iff.rfl⟩
  have fix := m.observed d (m.1.compose n) ⟨_,m.2.2.1,na⟩ i
  obtain ⟨_,l⟩ := n.total u
  obtain ⟨_,r⟩ := n.total w
  exact link (fix ⟨_,mx,l⟩ rfl rfl) (link (n.keep (d.gap_unit m.gap) s l r)
    (flip (fix ⟨_,my,r⟩ rfl rfl)))

theorem PivotMove.radial (i : ImagePoint Q e o x) : Radial Q e x := by
  obtain ⟨u,t⟩ := m.1.total x
  have g := m.gap
  have j := (d.gap_low g u).mpr (link ((d.gap_low g x).mp i) (m.1.stays t))
  rcases j with rfl|⟨_,n,no',nu⟩
  · exact .inl (d.gap_unique g (image_self Q e _) i (m.back d m.2.1 t ident))
  right
  rintro ⟨k,l,r⟩
  have nk : ¬ Origin Q k := fun a => a e (d.symm _ _ l)
  have same : Same Q k e x := by
    intro w rw
    exact ⟨fun h => (rw.resolve_right (fun miss => miss ⟨e,d.symm _ _ l,d.symm _ _ h⟩)) ▸ r,
      fun h => (rw.resolve_right (fun miss => miss ⟨x,d.symm _ _ r,d.symm _ _ h⟩)) ▸ l⟩
  have stop := (n.compare nk no' nu).mpr (m.1.keep nk same m.2.1 t)
  exact d.origin k ((stop k (.inl rfl)).mpr l)

theorem PivotMove.round (h : AlongPencil Q f D) (v : D o o) (t : D x y) : SameRow Q x y := by
  intro k
  obtain ⟨_,_,n,nk,i,_⟩ := d.orbits k
  obtain ⟨_,nx⟩ := n.left x
  obtain ⟨_,ny⟩ := n.left y
  exact (n.edge nx nk).trans ((m.observed d h v n t nx ny _ (m.radial d i)).trans
    (n.edge ny nk).symm)

end

/-! ## NativeTranslationOnto -/
section
open AreaLaw
open NativeIncidencePlane (Same)
variable {X : Type} {Q : X → X → Prop}
variable {e f i j k x y z w o a b c r s t u v l : X}
variable {q : X}
variable {M : X → X → Prop}
variable (d : MotionCore Q e f o) (m : PivotMove Q e f o a M)
include d m

theorem PivotMove.slide : Slide Q f (SaturateRows Q M) := by
  obtain ⟨⟨_,l,le⟩,⟨_,r,ra⟩⟩ := m.wings d
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro x
    obtain ⟨_,mx⟩ := m.1.total x
    exact ⟨_,_,mx,fun _ => Iff.rfl⟩
  · intro y
    obtain ⟨x,hx⟩ := l.total y
    obtain ⟨z,mz⟩ := m.1.total x
    have s := m.round d (l.compose m.1) ⟨_,le,m.2.1⟩ ⟨_,hx,mz⟩
    exact ⟨x,z,mz,fun w => (s w).symm⟩
  · rintro k x y u v nk ⟨b,mx,au⟩ ⟨c,my,bv⟩
    have i : Same Q k b u := fun w _ => au w
    have j : Same Q k c v := fun w _ => bv w
    refine ⟨fun s => link (flip i) (link (m.1.keep nk s mx my) j),fun s => ?_⟩
    obtain ⟨_,rb⟩ := r.total b
    obtain ⟨_,rc⟩ := r.total c
    have p := m.round d (m.1.compose r) ⟨_,m.2.2.1,ra⟩ ⟨_,mx,rb⟩
    have q := m.round d (m.1.compose r) ⟨_,m.2.2.1,ra⟩ ⟨_,my,rc⟩
    exact link (fun w _ => p w) (link (r.keep nk (link i (link s (flip j))) rb rc)
      (fun w _ => (q w).symm))
  rintro _ _ ⟨_,u,t⟩
  exact link (m.1.stays u) (fun w _ => t w)

theorem PivotMove.spine : Spine Q e f o := by
  have t := m.slide d
  have w : Slide Q f (Reverse (SaturateRows Q M)) :=
    ⟨parallel_reverse t.toParallel,fun v => flip (t.along v)⟩
  exact MotionSketch.spine ⟨d,⟨_,w,o,m.2.1,fun _ => Iff.rfl⟩,d.gap_unit m.gap⟩

end

/-! ## NativeIntrinsicTestOffset -/
section
open NativeIncidencePlane (Origin)
open AreaLaw
variable {X : Type} {Q : X → X → Prop}
variable {e f g x w o b v : X}
variable {n : X}
variable {M N : X → X → Prop}

theorem offset_spine (d : MotionCore Q e f o) (ne : ¬ Origin Q e)
    (w : ∃ M x, AlongPencil Q f M ∧ M o e ∧ M x o) : Spine Q e f o := by
  obtain ⟨M,x,m,me,mx⟩ := w
  have g : Gap Q f o := ⟨e,ne,m.stays me⟩
  rcases (d.gap_low g x).mpr (flip (m.stays mx)) with rfl|⟨N,n,no',nx⟩
  · exact (axis_live d g (m.keep ne ident mx me)).elim
  obtain ⟨b,nb⟩ := n.onto e
  have live : ¬ Origin Q b := by
    intro hb
    obtain rfl := d.pin_origin hb
    exact axis_live d g ((n.compare ne no' nb).mp ident)
  have v : PivotMove Q e f o b (Via N M) :=
    ⟨along_via n (d.gap_high g) m,⟨x,o,nx,mx,no'⟩,⟨o,e,no',me,nb⟩,live⟩
  exact v.spine d

end

/-! ## NativeRoleSite -/
section
open NativeIncidencePlane (Origin Radial)
open AreaLaw
variable {X : Type} {Q : X → X → Prop}
variable {e f g j k x y z o a b c r s t u v l d m : X}
variable {M D : X → X → Prop}

theorem WeakSite.axis_image (g : WeakSite Q e f o) (rx : Radial Q e x) :
    ImagePoint Q e o x := by
  obtain ⟨_,_,fix,v⟩ := g.read x
  obtain rfl := fix rx
  exact v.imp id (fun ⟨_,j,k,l,_⟩ => ⟨_,j,k,l⟩)

theorem WeakSite.sections (g : WeakSite Q e f o) (m : Slide Q f M) (me : M o e)
    (ne : ¬ Origin Q e) : TwoSections Q e f o := by
  refine ⟨?_,fun _ z => ⟨g.zero z,g.pin m me ne z⟩,?_⟩
  · intro x
    obtain ⟨a,s,_,h|⟨D,d,k,t,p⟩⟩ := g.read x
    · exact .inl (h ▸ s)
    obtain ⟨y,u⟩ := d.onto x
    exact .inr ⟨D,y,d,k,u,(d.compare ne t u).mpr s,fun _ _ b c => (p _ b).trans (p _ c).symm⟩
  intro x y rx ry h
  exact g.origin y ((g.low m me ne (g.axis_image rx) y ry).mpr h)

theorem WeakSite.spine (g : WeakSite Q e f o) (m : Slide Q f M) (me : M o e)
    (ne : ¬ Origin Q e) : Spine Q e f o := by
  obtain ⟨_,d,ef,_⟩ := g.exchange
  have nf : ¬ Origin Q f := fun hf => ne ((d.origin ef).mpr hf)
  have r := section_resolve g.origin ne nf (g.sections m me ne) g.exchange
  have rot := slice_normalize g.origin d ef ne r g.thin g.sweep
  obtain ⟨a,k⟩ := m.onto o
  exact offset_spine ⟨g.origin,fun h => g.reverse (g.low m me ne h),g.exchange,rot,r⟩
    ne ⟨M,a,slide_relation m,me,k⟩

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

/-! ## SymmetryTrackFrame -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation AreaLaw
open NativeIncidencePlane (Origin Radial)
variable {X : Type} {K : X → X → X → Prop}
variable {e f o a b c h i m x y z w u v t : X}
open OrbitTest
open RayCycle Temperature
open NativeIncidencePlane (Same)
variable {D : X → X → Prop}
variable {M N : X → X → Prop}
local notation "L" => Links K

/-- Only the incidence row on the first pencil needs a representative.
    There is no comparison against an assigned scalar label. -/
theorem sx_address (r : Radial L e a) (h : Same L e x a) : Address K e x := by
  refine ⟨a,r,?_⟩
  intro M N t u m et eu
  exact (total_on_line h (m.1.aligned eu)).trans
    ((m.probe_row eu (fun _ => Iff.rfl)).symm.trans (m.probe_row et (fun _ => Iff.rfl)))

theorem sx_distinguish (g : br_base K e f o) (ho : Origin L o) (live : ¬ Origin L e)
    (ax : AxisOrbit K e o) (rot : RawOrient K e) (det : Detects L e f) :
    rl_detect L e f := by
  obtain ⟨_,m,me⟩ := g.2.2
  have nf := fun (h : Origin L f) => live (fun t q => ho t
    ((m.along me t (.inr (fun ⟨z,r,_⟩ => h z r))).mpr q))
  intro x y u v
  obtain ⟨_,p,px⟩ := rl_translate ho live ax (br_orient g rot) m.toParallel me x
  exact detects_row det (fun _ _ => links_swap) ho live nf p px u v

/-- Construct a transverse mark, preserving all rows. No scan,
    exponent or triangle of a comparison table occurs here. -/
theorem sx_frame (g : br_base K e f o) (row : ConstantRow K o e)
    (ho : Origin L o) (thin : Thin L) (ax : AxisOrbit K e o) (ex : L e x)
    (rot : RawOrient K e) (det : Detects L e f) :
    ∃ i, Partner K f i ∧ Trial K e i o ∧ Spine L e i o := by
  have ne : ¬ Origin L e := fun z => z _ ex
  have joint := sx_distinguish g ho ne ax rot det
  obtain ⟨_,pt,et⟩ := bn_probe g ho ax.1 ex
  obtain ⟨i,D,pi,h⟩ := br_exchange g ne ho ax joint rot
  have sep : rl_detect L e i := fun x y a b => joint x y a ((cm_partner_same pi x y).mp b)
  obtain ⟨ei,ie,_⟩ := se_swap h
  have c := se_coupled h sep et pt
  have w : Trial K e i o :=
    ⟨row,ho,ax,br_orient g rot,_,g.2.1 _ c,ei,ie,fun _ _ _ _ _ => c.stable⟩
  obtain ⟨M,m,oe⟩ := g.2.2
  have sl := (br_slide pi).mp m
  have site := w.site ne thin sep sl oe g.1
  exact ⟨i,pi,w,site.spine sl oe ne⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

/-! ## NativeTransposeLinear -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation
open NativeIncidencePlane (Plus)
open AreaLaw
open PencilMoves (product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}
variable {n : X}
variable {D : X → X → Prop}
variable (p : Spine Q e f o)
include p

theorem add_first (s : IntrinsicSum Q x y z) (l : Projective.pairing Q e x w a)
    (r : Projective.pairing Q e y w b) (t : Plus Q e f a b c) :
    Projective.pairing Q e z w c := by
  obtain ⟨_,probe,h⟩ := s
  obtain ⟨_,_,gx⟩ := p.cover x
  obtain ⟨_,_,gy⟩ := p.cover y
  obtain ⟨_,_,gz⟩ := p.cover z
  obtain ⟨_,_,gw⟩ := p.cover w
  obtain ⟨u,v⟩ := p.incidence.sum_coords p.moves probe gx gy gz h
  obtain ⟨_,i⟩ := adjoint_exists p gw.1
  obtain ⟨_,j⟩ := adjoint_exists p gw.2.1
  obtain ⟨_,xi⟩ := p.product gx.1 i.1
  obtain ⟨_,xj⟩ := p.product gx.2.1 j.1
  obtain ⟨_,yi⟩ := p.product gy.1 i.1
  obtain ⟨_,yj⟩ := p.product gy.2.1 j.1
  obtain ⟨_,zi⟩ := p.product gz.1 i.1
  obtain ⟨_,zj⟩ := p.product gz.2.1 j.1
  have m := Seed.moves p.incidence p.moves
  obtain ⟨_,lhs⟩ := m.sum_exists p.origin (product_axis xi) (product_axis xj)
  obtain ⟨_,rhs⟩ := m.sum_exists p.origin (product_axis yi) (product_axis yj)
  obtain rfl := pair_unique p l (pair_grid p gx gw i j xi xj lhs)
  obtain rfl := pair_unique p r (pair_grid p gy gw i j yi yj rhs)
  exact pair_grid p gz gw i j zi zj
    (p.plus_medial (p.right_dist u xi yi zi) (p.right_dist v xj yj zj) lhs rhs t)

theorem normal_pair (anc : Anchor Q e) (n : Normal Q x) : Projective.pairing Q e x x e := by
  obtain ⟨u,b,ho,s,k⟩ := n
  obtain rfl := p.pin ho
  obtain ⟨_,rb,v,_⟩ := pair_value p b x
  obtain ⟨_,rx,t,_⟩ := pair_value p x x
  have m := Seed.moves p.incidence p.moves
  obtain ⟨_,add⟩ := m.sum_exists p.origin rb rx
  have eq := pair_unique p (add_first p s v t add) (origin_pair p x)
  obtain ⟨_,h,neg⟩ := (anchor_edge p.incidence p.moves anc rb).mp ((pair_hit p v).mp k)
  have e' := m.cancel p.origin (eq ▸ add) (m.commute p.origin (p.pin h ▸ neg))
  exact e' ▸ t

theorem image_norm (anc : Anchor Q e) (d : Bridge Q Q D) (m : D e g) :
    Projective.pairing Q e g g e := by
  apply normal_pair p anc
  obtain ⟨_,_,h,_,s,k⟩ := anc
  exact normal_image d m ⟨_,_,h,s,k⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation AreaLaw

/-! ## ReturnIntersectionBasis -/
section
open PencilMoves (zero_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a k l m x y u v t : X}
open OrbitTest
open RayCycle Temperature
variable {s n g : X}
variable {r : X}

theorem ix_origin (s : Start Q e f o) : idc_core Q e f o o := by
  have p := s.1.spine
  have v := idc_closed Q e f o
  obtain ⟨_,neg⟩ := (Seed.moves p.incidence p.moves).solve p.origin (.inl rfl) (zero_axis p.origin)
  exact v.2.1 v.1 (v.2.2.1 v.1 neg) neg

theorem ix_upright (s : Start Q e f o) : idc_core Q e f o f :=
  (idc_closed Q e f o).2.2.2.2.2.2 (ix_origin s) (idc_unit Q e f o)
    (s.1.spine.incidence.mark s.1.spine.origin)

theorem ix_scale (s : Start Q e f o) (u : idc_core Q e f o a)
    (v : idc_core Q e f o x) (r : ProjectiveScale Q e a x y) : idc_core Q e f o y := by
  have p := s.1.spine
  have cl := idc_closed Q e f o
  obtain ⟨_,_,g⟩ := p.cover x
  obtain ⟨l,t⟩ := ix_coords s v g
  obtain ⟨_,_,m,n,k⟩ := scaled_axes p g r
  exact cl.2.2.2.2.2.2 (cl.2.2.2.1 u l m) (cl.2.2.2.1 u t n) k

theorem ix_normal (s : Start Q e f o) (u : Projective.pairing Q e x x e) : Normal Q x := by
  have p := s.1.spine
  obtain ⟨y,n⟩ := (negate_bridge p).right x
  obtain ⟨a,ra,v,_⟩ := pair_value p y x
  have l := Seed.moves p.incidence p.moves
  obtain ⟨_,t⟩ := l.sum_exists p.origin ra u.1
  have eq := pair_unique p (add_first p n v u t) (origin_pair p x)
  exact ⟨_,_,p.origin,n,(pair_hit p v).mpr ((gp_grid_contact s ra).mpr
    (l.commute p.origin (eq ▸ t)))⟩

end

/-! ## ReturnExposureColumn -/
section
open NativeIncidencePlane (Origin)
open PencilMoves (zero_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h i j k m x y z w u v t : X}
open OrbitTest
open RayCycle Temperature
variable {s n : X}

/-- Testing a point for the origin reduces to an axial test. -/
theorem ev_origin (p : Spine Q e f o) (x : X) : Origin Q x ∨ ¬ Origin Q x := by
  obtain ⟨_,_,m,xa,ra⟩ := p.orbits.transitive x
  exact (p.split ra).imp (m.origin xa).mpr (fun n z => n ((m.origin xa).mp z))

/-- A displacement invisible to the probes missing y vanishes
    at every point of the annihilator, including the origin. -/
theorem ev_offset (p : Spine Q e f o) (s : ev_step Q x y u) (d : IntrinsicSum Q x v u)
    (yw : Projective.pairing Q e y w o) : Projective.pairing Q e v w o := by
  rcases ev_origin p w with hw|nw
  · obtain rfl := p.pin hw
    exact pair_origin p v
  have same := s w ((silent_iff p nw).mpr yw)
  obtain ⟨a,ra,xa,_⟩ := pair_value p x w
  have ua : Projective.pairing Q e u w a := by
    refine ⟨ra,?_⟩
    intro t z tz
    obtain ⟨i,wi,iz⟩ := pj_direction tz
    have transfer (j : X) : Q j i ↔ Q j z :=
      ⟨fun hit => p.symmetric ((iz j).mp (p.symmetric hit)),
        fun hit => p.symmetric ((iz j).mpr (p.symmetric hit))⟩
    exact (xa.2 t z tz).trans ((transfer x).symm.trans ((same i wi).trans (transfer u)))
  obtain ⟨_,rb,vb,_⟩ := pair_value p v w
  have op := Seed.moves p.incidence p.moves
  obtain ⟨_,ab⟩ := op.sum_exists p.origin ra rb
  obtain rfl := pair_unique p (add_first p d xa vb ab) ua
  exact op.cancel p.origin ab (op.plus_zero ra p.origin) ▸ vb

/-- The annihilator detects exactly the direction of y.
    When y is zero all probes must agree. -/
theorem ev_along (p : Spine Q e f o) (s : ev_step Q x y u) : AlongColumn Q e x y u := by
  rcases ev_origin p y with hy|ny
  · have yz := p.pin hy
    subst y
    have row : SameRow Q x u := fun k => s k (fun t _ => p.origin t) k (.inl rfl)
    obtain ⟨_,_,_,_,_,_,gx,go,a,b,xx⟩ :=
      (p.incidence.intrinsic_sum p.moves _ _ _).mpr ((sum_laws p).reversible.zero p.origin x).2
    exact ⟨e,o,⟨.inl rfl,Eq,o,identity_dilation Q,rfl,rfl,fun _ => Iff.rfl⟩,
      (p.incidence.intrinsic_sum p.moves _ _ _).mp
        ⟨_,_,_,_,_,_,gx,go,a,b,pj_grid p xx row⟩⟩
  obtain ⟨_,d⟩ := gap_displace p u x
  obtain ⟨_,yw,ker⟩ := pj_annihilator p ny
  obtain ⟨_,a⟩ := along_scale p ny (ker _ (ev_offset p s d yw))
  exact ⟨_,_,a,d⟩

theorem ev_observe (p : Spine Q e f o) (s : AlongColumn Q e x y u) : ev_step Q x y u := by
  obtain ⟨_,v,c,d⟩ := s
  intro k q t rt
  rcases ev_origin p k with hk|nk
  · have hy : Origin Q y := fun i => q i (swap_radial (zero_axis hk))
    have yz := p.pin hy
    subst y
    have hv := p.pin (show Origin Q v from fun i h =>
      p.origin e (p.symmetric ((pair_hit p
        (scale_pairing_left p c (origin_pair p i) (p.times_zero_right c.1))).mp h)))
    subst v
    exact (sum_laws p).single ((sum_laws p).reversible.zero p.origin x).2 d t
  have zero := scale_pairing_left p c (silent_pair p q) (p.times_zero_right c.1)
  obtain ⟨_,ra,xa,_⟩ := pair_value p x k
  have ua := add_first p d xa zero ((Seed.moves p.incidence p.moves).plus_zero ra p.origin)
  obtain ⟨i,sc⟩ := radial_scale p nk rt
  exact (xa.2 i t sc).symm.trans (ua.2 i t sc)

theorem ev_column (p : Spine Q e f o) : ev_step Q x y u ↔ AlongColumn Q e x y u :=
  ⟨ev_along p,ev_observe p⟩

theorem ev_path (p : Spine Q e f o) : ev_link Q x y u v ↔ ShearPath Q e x y u v := by
  constructor
  · intro r A h
    exact r A ⟨fun _ _ _ c => h.left (ev_along p c),
      fun _ _ _ c => h.right (ev_along p c),fun _ _ => h.flat⟩
  intro r A h
  exact r A ⟨fun c => h.1 _ _ _ (ev_observe p c),
    fun c => h.2.1 _ _ _ (ev_observe p c),h.2.2 _ _⟩

end

/-! ## ReturnExposurePull -/
section
open NativeIncidencePlane (Grid)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b h i j k l x z w u v t : X}
open OrbitTest
open RayCycle Temperature
variable {M : X → X → Prop}
variable {s g : X}

/-- Pull every observation back to the source, even for singular changes. -/
def ev_pull (Q M : X → X → Prop) :=
  (∀ x, ∃ u, M x u) ∧ ∀ k, ∃ j, ∀ {x u}, M x u → SameProbes Q x j u k

def ev_replace (Q : X → X → Prop) (e f i j x z : X) :=
  ∃ a b u v, Grid Q e f a b x ∧ ProjectiveScale Q e a i u ∧
    ProjectiveScale Q e b j v ∧ IntrinsicSum Q u v z

theorem ev_pull_change (p : Spine Q e f o) (i j : X) :
    ev_pull Q (ev_replace Q e f i j) := by
  constructor
  · intro x
    obtain ⟨_,_,gx⟩ := p.cover x
    obtain ⟨u,s⟩ := scale_full p gx.1 i
    obtain ⟨v,t⟩ := scale_full p gx.2.1 j
    obtain ⟨z,r⟩ := sum_full p u v
    exact ⟨z,_,_,_,_,gx,s,t,r⟩
  intro k
  obtain ⟨a,ra,ia,_⟩ := pair_value p i k
  obtain ⟨b,rb,jb,_⟩ := pair_value p j k
  obtain ⟨_,ac⟩ := adjoint_exists p ra
  obtain ⟨_,bd⟩ := adjoint_exists p rb
  obtain ⟨l,gl⟩ := p.incidence.make p.moves ac.1 bd.1
  refine ⟨l,?_⟩
  rintro x z ⟨_,_,_,_,gx,s,t,r⟩
  obtain ⟨_,ua⟩ := p.product gx.1 ra
  obtain ⟨_,vb⟩ := p.product gx.2.1 rb
  obtain ⟨_,sum⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin
    (product_axis ua) (product_axis vb)
  have g := pair_grid p gx gl (ac.reverse p) (bd.reverse p) ua vb sum
  have h := add_first p r (scale_pairing_left p s ia ua) (scale_pairing_left p t jb vb) sum
  exact (probe_equal p g h).mpr rfl

theorem ev_axis_map (p : Spine Q e f o) (s : ProjectiveScale Q e a i z) (j : X) :
    ev_replace Q e f i j a z := by
  obtain ⟨w,sw⟩ := scale_full p (zero_axis p.origin) j
  obtain rfl := pj_zero p p.origin sw
  exact ⟨_,_,_,_,p.row_zero s.1,s,sw,((sum_laws p).reversible.zero p.origin z).2⟩

theorem ev_mark_map (p : Spine Q e f o) (i j : X) :
    ev_replace Q e f i j f j := by
  obtain ⟨w,sw⟩ := scale_full p (zero_axis p.origin) i
  obtain rfl := pj_zero p p.origin sw
  obtain ⟨_,_,gj⟩ := p.cover j
  have h := (p.incidence.projective_scale p.moves e j j).mpr
    ⟨.inl rfl,_,_,_,_,gj,p.unit_left gj.1,p.unit_left gj.2.1,gj⟩
  exact ⟨_,_,_,_,p.incidence.mark p.origin,sw,h,((sum_laws p).reversible.zero p.origin j).1⟩

end

/-! ## ReturnExposureNatural -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}
open OrbitTest
open RayCycle Temperature
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {s n g : X}

theorem ev_pull_add (p : Spine Q e f o) (m : ev_pull Q M)
    (mx : M x u) (my : M y v) (mz : M z w) (s : IntrinsicSum Q x y z) :
    IntrinsicSum Q u v w := by
  obtain ⟨t,add⟩ := sum_full p u v
  have row : SameRow Q t w := by
    intro k
    obtain ⟨j,nj⟩ := m.2 k
    obtain ⟨_,ra,xa,_⟩ := pair_value p x j
    obtain ⟨_,rb,yb,_⟩ := pair_value p y j
    obtain ⟨_,ab⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin ra rb
    have tk := add_first p add ((probe_pair p (nj mx) _).mp xa) ((probe_pair p (nj my) _).mp yb) ab
    have wk := (probe_pair p (nj mz) _).mp (add_first p s xa yb ab)
    exact (pair_hit p tk).trans (pair_hit p wk).symm
  obtain ⟨_,_,_,_,_,_,gu,gv,i,j,gt⟩ := (p.incidence.intrinsic_sum p.moves _ _ _).mpr add
  exact (p.incidence.intrinsic_sum p.moves _ _ _).mp
    ⟨_,_,_,_,_,_,gu,gv,i,j,pj_grid p gt row⟩

theorem ev_pull_scale (p : Spine Q e f o) (m : ev_pull Q M)
    (mx : M x u) (my : M y v) (s : ProjectiveScale Q e a x y) :
    ProjectiveScale Q e a u v := by
  obtain ⟨t,sc⟩ := scale_full p s.1 u
  have row : SameRow Q t v := by
    intro k
    obtain ⟨j,nj⟩ := m.2 k
    obtain ⟨_,rb,xb,_⟩ := pair_value p x j
    obtain ⟨_,ab⟩ := p.product s.1 rb
    have tk := scale_pairing_left p sc ((probe_pair p (nj mx) _).mp xb) ab
    have vk := (probe_pair p (nj my) _).mp (scale_pairing_left p s xb ab)
    exact (pair_hit p tk).trans (pair_hit p vk).symm
  obtain ⟨r,D,z,d,de,du,zt⟩ := sc
  exact ⟨r,D,z,d,de,du,fun i => (zt i).trans (row i)⟩

theorem ev_pull_step (p : Spine Q e f o) (m : ev_pull Q M) (mx : M x u)
    (my : M y v) (mz : M z w) (s : ev_step Q x y z) : ev_step Q u v w := by
  obtain ⟨a,t,sc,sm⟩ := (ev_column p).mp s
  obtain ⟨b,mb⟩ := m.1 t
  exact (ev_column p).mpr ⟨_,_,ev_pull_scale p m my mb sc,ev_pull_add p m mx mb mz sm⟩

theorem ev_pull_row (m : ev_pull Q M) (mu : M x u) (mv : M x v) : SameRow Q u v := by
  intro k
  obtain ⟨j,r⟩ := m.2 k
  exact (identity_probe _ _).symm.trans (((r mu Eq (identity_dilation Q)).symm.trans
    (r mv Eq (identity_dilation Q))).trans (identity_probe _ _))

/-- All observable substitutions preserve equivalence of ordered pairs.
    The images of a point need only agree as rows. -/
theorem ev_natural (p : Spine Q e f o) (m : ev_pull Q M) (r : ev_link Q x y u v)
    (xa : M x a) (yb : M y b) (uc : M u c) (vd : M v d) : ev_link Q a b c d := by
  intro S h t
  let A := fun x y => ∃ a b, M x a ∧ M y b ∧ S a b
  have act : ev_test Q A := by
    refine ⟨?_,?_,?_⟩
    · rintro i j k st ⟨l,n,il,jn,g⟩
      obtain ⟨w,kw⟩ := m.1 k
      exact ⟨_,_,kw,jn,h.1 l n w (ev_pull_step p m il jn kw st) g⟩
    · rintro i j k st ⟨l,n,il,jn,g⟩
      obtain ⟨w,kw⟩ := m.1 k
      exact ⟨_,_,il,kw,h.2.1 l n w (ev_pull_step p m jn il kw st) g⟩
    rintro i j ⟨l,n,il,in',g⟩
    obtain ⟨w,jw⟩ := m.1 j
    have same : ev_step Q n l l := fun _ _ t _ => ev_pull_row m in' il t
    exact ⟨_,_,jw,jw,h.2.2 _ _ (h.2.1 l n l same g)⟩
  obtain ⟨i,j,ui,vj,s⟩ := r A act ⟨_,_,xa,yb,t⟩
  exact h.2.1 c j d (fun _ _ t _ => ev_pull_row m vj vd t)
    (h.1 i j c (fun _ _ t _ => ev_pull_row m ui uc t) s)

end

/-! ## ReturnReflexOffset -/
section
open NativeIncidencePlane (Origin Radial)
open PencilMoves (zero_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b d h i k x y z w u v t : X}
open OrbitTest
open RayCycle Temperature
open NativeIncidencePlane (Same)
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {s : X}

/-- A change sends the empty row to w and preserves agreement
    on each live pencil. The reverse implication is unnecessary. -/
def rf_axis (Q M : X → X → Prop) (w : X) :=
  (∀ x, ∃ u, M x u) ∧ (∀ {x u}, Origin Q x → M x u → SameRow Q w u) ∧
  ∀ {k x y u v}, ¬ Origin Q k → Same Q k x y → M x u → M y v → Same Q k u v

theorem rf_offset (p : Spine Q e f o) (h : rf_axis Q M w) (mx : M x u) :
    ev_step Q w x u := by
  intro k quiet t rt
  rcases ev_origin p k with hk|nk
  · have hx : Origin Q x := fun i => quiet i (swap_radial (zero_axis hk))
    exact h.2.1 hx mx t
  obtain ⟨z,mz⟩ := h.1 o
  have same : Same Q k o x :=
    fun i ri => ⟨fun v => (p.origin i v).elim, fun v => (quiet i ri v).elim⟩
  exact (h.2.1 p.origin mz t).trans (h.2.2 nk same mz mx t rt)

/-- All displacements from w form a single dilation. A point on
    the actual radial line may have several names for its row. -/
theorem rf_affine (p : Spine Q e f o) (h : rf_axis Q M w) :
    ∃ a, Radial Q e a ∧ ∀ {x u}, M x u →
      ∃ v, ProjectiveScale Q e a x v ∧ IntrinsicSum Q w v u := by
  let D : X → X → Prop := fun x s => Radial Q x s ∧
    ∃ u v, M x u ∧ IntrinsicSum Q w v u ∧ SameRow Q s v
  have lift {x u} (mx : M x u) :
      ∃ s v, D x s ∧ SameRow Q s v ∧ IntrinsicSum Q w v u := by
    obtain ⟨_,v,⟨_,_,s,d,_,xs,sv⟩,sum⟩ := ev_along p (rf_offset p h mx)
    exact ⟨s,v,⟨d.ray xs,u,v,mx,sum,sv⟩,sv,sum⟩
  have dil : Dilation Q D := by
    refine ⟨?_,fun r => r.1,?_⟩
    · intro x
      obtain ⟨_,mx⟩ := h.1 x
      obtain ⟨s,_,ds,_⟩ := lift mx
      exact ⟨s,ds⟩
    rintro k x y s t nk xy ⟨_,u,v,mx,a,sv⟩ ⟨_,r,z,my,b,tz⟩ i ri
    have vz := (sum_laws p).reversible.back nk a b (h.2.2 nk xy mx my)
    exact (sv i).trans ((vz i ri).trans (tz i).symm)
  obtain ⟨a,da⟩ := dil.total e
  refine ⟨a,dil.ray da,?_⟩
  intro x u mx
  obtain ⟨s,v,ds,sv,sum⟩ := lift mx
  exact ⟨v,⟨dil.ray da,D,s,dil,da,ds,sv⟩,sum⟩

end

/-! ## ReturnReflexWitness -/
section
open NativeIncidencePlane (Origin Radial)
open PencilMoves (product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b d h j k l m x z w u v t : X}
open OrbitTest
open RayCycle Temperature
variable {n : X}

theorem rf_minus (p : Spine Q e f o) (anc : Anchor Q e)
    (ra : Radial Q e a) (rb : Radial Q e b) (ha : Q e a) (hb : Q e b) : a=b := by
  obtain ⟨_,oa,ea⟩ := (anchor_edge p.incidence p.moves anc ra).mp ha
  obtain ⟨_,ob,eb⟩ := (anchor_edge p.incidence p.moves anc rb).mp hb
  exact (Seed.moves p.incidence p.moves).cancel p.origin (p.pin oa ▸ ea) (p.pin ob ▸ eb)

/-- A live probe attaining any prescribed reading, even the zero reading. -/
theorem rf_live (p : Spine Q e f o) (nw : ¬ Origin Q w) (ra : Radial Q e a) :
    ∃ k, ¬ Origin Q k ∧ Projective.pairing Q e w k a := by
  obtain ⟨v,hv⟩ := row_probe_value p nw ra
  rcases ev_origin p v with ov|nv
  · obtain rfl := p.pin ov
    obtain rfl := pair_unique p hv (pair_origin p w)
    obtain ⟨_,j,m,wj,rj⟩ := p.orbits.transitive w
    obtain ⟨k,kf⟩ := m.right f
    have nk : ¬ Origin Q k := fun ok => p.upright ((m.origin kf).mp ok)
    have test := m.flip.same kf (p.bridge_pin m.flip) wj ((p.low j).mp rj)
    exact ⟨k,nk,silent_pair p (fun t rt h => p.origin _ ((test t rt).mpr h))⟩
  exact ⟨v,nv,hv⟩

/-- Choose a single contact at which the known coefficient b
    produces a hit. That same hit detects any competing coefficient. -/
theorem rf_detector (p : Spine Q e f o) (anc : Anchor Q e)
    (nw : ¬ Origin Q w) (rb : Radial Q e b) :
    ∃ x k, Q x k ∧ ∀ {a v u}, ProjectiveScale Q e a x v → IntrinsicSum Q w v u →
      (Q u k ↔ a=b) := by
  have op := Seed.moves p.incidence p.moves
  obtain ⟨_,n,_,rn,_,hn⟩ := id anc
  have en := p.symmetric hn
  obtain ⟨l,bn⟩ := p.product rb rn
  obtain ⟨d,ld⟩ := op.solve p.origin (product_axis bn) rn
  have dl := op.commute p.origin ld
  obtain ⟨k,nk,wk⟩ := rf_live p nw ((p.incidence.projective_plus p.moves _ _ _).mpr ld).2.1
  obtain ⟨x,kx⟩ := row_probe_value p nk rn
  have hit := p.symmetric ((pair_hit p kx).mpr en)
  obtain ⟨j,rj,xk,_⟩ := pair_value p x k
  obtain rfl := rf_minus p anc rj rn ((pair_hit p xk).mp hit) en
  refine ⟨x,k,hit,?_⟩
  intro a v u sc sum
  constructor
  · intro h
    obtain ⟨_,aj⟩ := p.product sc.1 rj
    obtain ⟨_,dp⟩ := op.sum_exists p.origin wk.1 (product_axis aj)
    have uk := add_first p sum wk (scale_pairing_left p sc xk aj) dp
    have eq := rf_minus p anc dp.1 rj ((pair_hit p uk).mp h) en
    have t := op.cancel p.origin (eq ▸ dp) dl
    exact p.cancel_right (fun z => z _ hn) (t ▸ aj) bn
  intro eq
  obtain rfl := eq
  exact (pair_hit p (add_first p sum wk (scale_pairing_left p sc xk bn) dl)).mpr en

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation

/-! ## NativeAntipodeRepresent -/
section
open NativeIncidencePlane (Origin Radial Times)
open AreaLaw
variable {X : Type} {Q : X → X → Prop}
variable {e f x y z o a u t : X}
variable {n : X}

def SquareValue (Q : X → X → Prop) (e f a : X) :=
  ∃ x u, Adjoint Q e f x u ∧ Times Q e f x u a

theorem square_unit_ray (p : Spine Q e f o) (a : Anchor Q e) (x : X) :
    ∃ u, ¬ Origin Q u ∧ Radial Q u x ∧ Projective.pairing Q e u u e := by
  have n : Direction.Normalized Q e := by
    obtain ⟨_,_,ho,_,s,h⟩ := a
    exact ⟨_,_,ho,s,h⟩
  obtain ⟨u,r,k⟩ := Direction.pull_unit n (p.orbits.transitive x)
  refine ⟨u,?_,r,normal_pair p a k⟩
  obtain ⟨_,_,_,_,h⟩ := k
  exact fun z => z _ (p.symmetric h)

theorem square_scale (p : Spine Q e f o) (unit : Projective.pairing Q e u u e)
    (sc : ProjectiveScale Q e x u y) (d : Adjoint Q e f x t) (m : Times Q e f x t z) :
    Projective.pairing Q e y y z := by
  have yu := scale_pairing_left p sc unit (p.unit_right sc.1)
  obtain ⟨_,_,uy,_⟩ := pair_value p u y
  obtain rfl := adjoint_unique p (pair_hermitian p yu uy) d
  exact scale_pairing_left p sc uy m

theorem diagonal_square (p : Spine Q e f o) (a : Anchor Q e)
    (k : Projective.pairing Q e x x z) : SquareValue Q e f z := by
  obtain ⟨_,n,r,t⟩ := square_unit_ray p a x
  obtain ⟨_,sc⟩ := radial_scale p n r
  obtain ⟨_,d⟩ := adjoint_exists p sc.1
  obtain ⟨_,m⟩ := p.product sc.1 d.1
  exact ⟨_,_,d,pair_unique p (square_scale p t sc d m) k ▸ m⟩

end

/-! ## NativeIntrinsicTestAxes -/
section
open NativeIncidencePlane (Origin Radial Grid)
open AreaLaw
open NativeIncidencePlane (Same)
variable {X : Type} {Q : X → X → Prop}
variable {e f g k x y z o a b r s t u v l : X}
variable {D : X → X → Prop}

def ReadAxes (Q : X → X → Prop) (e f u v x z : X) :=
  ∃ a b, Projective.pairing Q e x u a ∧ Projective.pairing Q e x v b ∧ Grid Q e f a b z

variable (p : Spine Q e f o)
include p

theorem axes_probe (nu : ¬ Origin Q u)
    (a : Projective.pairing Q e x u r) (b : Projective.pairing Q e y u r) :
    Same Q u x y := by
  intro t rt
  obtain ⟨_,l⟩ := radial_scale p nu rt
  exact (a.2 _ _ l).symm.trans (b.2 _ _ l)

theorem axes_total (u v x : X) : ∃ z, ReadAxes Q e f u v x z := by
  obtain ⟨_,ra,xu,_⟩ := pair_value p x u
  obtain ⟨_,rb,xv,_⟩ := pair_value p x v
  obtain ⟨_,g⟩ := p.incidence.make p.moves ra rb
  exact ⟨_,_,_,xu,xv,g⟩

variable (d : Bridge Q Q D) (du : D e u) (dv : D f v)
include d du dv

theorem axes_same (xu : Projective.pairing Q e x u a) (xv : Projective.pairing Q e x v b)
    (yu : Projective.pairing Q e y u a) (yv : Projective.pairing Q e y v b) : SameRow Q x y := by
  have su := axes_probe p (fun h => p.unit ((d.origin du).mpr h)) xu yu
  have sv := axes_probe p (fun h => p.upright ((d.origin dv).mpr h)) xv yv
  obtain ⟨_,a⟩ := d.right x
  obtain ⟨_,b⟩ := d.right y
  have same := p.separate (d.flip.same du a b su) (d.flip.same dv a b sv)
  intro z
  obtain ⟨_,k⟩ := d.right z
  exact (d.edge a k).symm.trans ((same _).trans (d.edge b k))

variable (anc : Anchor Q e)
include anc

theorem axes_norm : Projective.pairing Q e u u e ∧ Projective.pairing Q e v v e ∧
    Projective.pairing Q e u v o := by
  obtain ⟨_,m,ef,_,_⟩ := p.exchange
  exact ⟨image_norm p anc d du,image_norm p anc (bridge_chain m d) ⟨_,ef,dv⟩,
    silent_pair p (silent_bridge d du dv ((Reproduction.silent_iff p p.upright).mpr (right_axes p).1))⟩

theorem axes_sum (ra : Radial Q e a) (rb : Radial Q e b) :
    ∃ x y z, ProjectiveScale Q e a u x ∧ ProjectiveScale Q e b v y ∧
      IntrinsicSum Q x y z ∧ Projective.pairing Q e z u a ∧ Projective.pairing Q e z v b := by
  obtain ⟨uu,vv,uv⟩ := axes_norm p d du dv anc
  obtain ⟨x,l⟩ := scale_full p ra u
  obtain ⟨y,r⟩ := scale_full p rb v
  obtain ⟨z,s⟩ := sum_full p x y
  have m := Seed.moves p.incidence p.moves
  exact ⟨x,y,z,l,r,s,
    add_first p s (scale_pairing_left p l uu (p.unit_right ra))
      (scale_pairing_left p r (square_zero_flip p uv) (p.times_zero_right rb))
      (m.plus_zero ra p.origin),
    add_first p s (scale_pairing_left p l uv (p.times_zero_right ra))
      (scale_pairing_left p r vv (p.unit_right rb)) (m.commute p.origin (m.plus_zero rb p.origin))⟩

theorem axes_onto (z : X) : ∃ x, ReadAxes Q e f u v x z := by
  obtain ⟨_,_,g⟩ := p.cover z
  obtain ⟨_,_,x,_,_,_,a,b⟩ := axes_sum p d du dv anc g.1 g.2.1
  exact ⟨x,_,_,a,b,g⟩

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

/-! ## ReturnIntersectionMotion -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation AreaLaw
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b d i j k l x y u v : X}
open OrbitTest
open RayCycle Temperature
variable {D : X → X → Prop}
variable {s g : X}
variable {r : X}

theorem ix_pair_bridge (s : Start Q e f o) (d : Transport (Projective.pairing Q e) D) :
    Bridge Q Q D := by
  refine ⟨d.1,d.2.1,?_⟩
  intro x y u v l r
  obtain ⟨_,_,g,_⟩ := pair_value s.1.spine x y
  exact (pair_hit s.1.spine g).trans (pair_hit s.1.spine ((d.2.2 l r _).mp g)).symm

/-- The same change of axes acts in both directions on generated points. -/
theorem ix_invariant (s : Start Q e f o) (a : idc_core Q e f o u) (b : idc_core Q e f o v)
    (d : Transport (Projective.pairing Q e) (ReadAxes Q e f u v)) {x y}
    (r : ReadAxes Q e f u v x y) : idc_core Q e f o x ↔ idc_core Q e f o y := by
  have cl := idc_closed Q e f o
  have forward {x y} (k : ReadAxes Q e f u v x y) (l : idc_core Q e f o x) :
      idc_core Q e f o y := by
    obtain ⟨_,_,i,j,g⟩ := k
    exact cl.2.2.2.2.2.2 (ix_pair s l a i) (ix_pair s l b j) g
  refine ⟨forward r,?_⟩
  intro l
  obtain ⟨_,ee⟩ := d.1 e
  obtain ⟨_,ff⟩ := d.1 f
  obtain ⟨_,_,g⟩ := s.1.spine.cover x
  obtain ⟨i,j⟩ := slot_axes s.1.spine g
  exact cl.2.2.2.2.2.2 (ix_pair s l (forward ee cl.1) ((d.2.2 r ee _).mp i))
    (ix_pair s l (forward ff (ix_upright s)) ((d.2.2 r ff _).mp j)) g

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

/-! ## NativeIntrinsicTestMotion -/
section
open Seed Direction Generation
open AreaLaw
open PencilMoves (product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f g i j k x y z w o a b r s t u v l : X}
variable {D : X → X → Prop}
variable (p : Spine Q e f o) (anc : Anchor Q e)
include p anc

theorem axes_pair (d : Bridge Q Q D) (du : D e u) (dv : D f v)
    (l : ReadAxes Q e f u v x z) (r : ReadAxes Q e f u v y w) (a : X) :
    Projective.pairing Q e x y a ↔ Projective.pairing Q e z w a := by
  obtain ⟨_,_,xu,xv,g⟩ := l
  obtain ⟨_,_,yu,yv,k⟩ := r
  obtain ⟨_,_,_,sa,sb,s,bu,bv⟩ := axes_sum p d du dv anc g.1 g.2.1
  have row := axes_same p d du dv xu xv bu bv
  obtain ⟨_,_,uy,_⟩ := pair_value p u y
  obtain ⟨_,_,vy,_⟩ := pair_value p v y
  obtain ⟨_,i⟩ := p.product g.1 uy.1
  obtain ⟨_,j⟩ := p.product g.2.1 vy.1
  obtain ⟨b,plus⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin (product_axis i) (product_axis j)
  have zw := pair_grid p g k (pair_hermitian p yu uy) (pair_hermitian p yv vy) i j plus
  have t := add_first p s (scale_pairing_left p sa uy i) (scale_pairing_left p sb vy j) plus
  have xy : Projective.pairing Q e x y b :=
    ⟨t.1,fun _ _ sc => (t.2 _ _ sc).trans (row _).symm⟩
  exact ⟨fun h => pair_unique p xy h ▸ zw,
    fun h => pair_unique p zw h ▸ xy⟩

end

/-! ## NativeNormSign -/
section
open Seed Direction Generation AreaLaw
variable {X : Type} {Q : X → X → Prop}
variable {e f o x t a : X}
variable (p : Spine Q e f o) (anc : Anchor Q e) (c : Abelian Q e f)
include p

theorem norm_square_fixed (h : SquareValue Q e f x) : Adjoint Q e f x x := by
  obtain ⟨_,_,a,t⟩ := h
  exact a.product p (a.reverse p) t t

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
