import ReturnGeneratedBase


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


open Concise.FieldModel
variable {G H : Type} [Base G] [Base H]
variable {P : G → X → Prop} {a₁ a₂ a₃ : G}

/-- Expand (a+b)(c+d), regrouping the two diagonal terms and the two
    cross terms. All intermediate scalars are on the recovered axis. -/
theorem ge_quad_product (p : Spine Q e f o)
    (ab : Plus Q e f a b u) (cd : Plus Q e f c d v)
    (ac : Times Q e f a c x) (bd : Times Q e f b d y)
    (ad : Times Q e f a d z) (bc : Times Q e f b c w)
    (diag : Plus Q e f x y i) (cross : Plus Q e f z w j)
    (sum : Plus Q e f i j k) : Times Q e f u v k := by
  obtain ⟨_,av⟩ := p.product (product_axes ac).1 cd.1
  obtain ⟨_,bv⟩ := p.product (product_axes bc).1 cd.1
  obtain ⟨_,uv⟩ := p.product ab.1 cd.1
  have rows := p.right_dist ab av bv uv
  have first := p.left_dist cd ac ad av
  have last := p.left_dist cd bc bd bv
  have total := p.plus_medial first
    ((Seed.moves p.incidence p.moves).commute p.origin last) diag cross sum
  exact (p.incidence.single p.moves rows total) ▸ uv

/-- Evaluate A + B√d by mapping each coefficient and multiplying the
    second image by the chosen self-adjoint root r. -/
def ge_quad_eval (Q : X → X → Prop) (e f r : X) (P : G → X → Prop)
    (t : Ordered.Total G) (D : Ordered.Rad G) (u : Ordered.Ext t D) (x : X) : Prop :=
  ∃ a b c, P u.re a ∧ P u.im b ∧ Times Q e f b r c ∧ Plus Q e f a c x

variable {τ : Ordered.Total G} {δ : Ordered.Rad G} {u₁ u₂ : Ordered.Ext τ δ}

theorem ge_quad_add (p : Spine Q e f o) (m : ge_map Q e f o P)
    (hx : ge_quad_eval Q e f r P τ δ u₁ x) (hy : ge_quad_eval Q e f r P τ δ u₂ y)
    (hz : ge_quad_eval Q e f r P τ δ (u₁+u₂) z) : Plus Q e f x y z := by
  obtain ⟨_,_,_,xa,xb,br,sumx⟩ := hx
  obtain ⟨_,_,_,ya,yb,dr,sumy⟩ := hy
  obtain ⟨_,_,_,za,zb,fr,sumz⟩ := hz
  exact p.plus_medial sumx sumy (ge_plus m xa ya za)
    (p.right_dist (ge_plus m xb yb zb) br dr fr) sumz

theorem ge_quad_mul (s : Start Q e f o) (m : ge_map Q e f o P)
    (da : P δ.d a) (rr : Times Q e f r r a)
    (hx : ge_quad_eval Q e f r P τ δ u₁ x) (hy : ge_quad_eval Q e f r P τ δ u₂ y)
    (hz : ge_quad_eval Q e f r P τ δ (u₁*u₂) z) : Times Q e f x y z := by
  have p := s.1.spine
  have ab : Abelian Q e f := cx_ab s
  obtain ⟨_,_,_,xa,xb,br,sumx⟩ := hx
  obtain ⟨_,_,_,yc,yd,dr,sumy⟩ := hy
  obtain ⟨_,_,_,za,zb,fr,sumz⟩ := hz
  obtain ⟨_,ac⟩ := m.1 (u₁.re * u₂.re)
  obtain ⟨_,bd⟩ := m.1 (u₁.im * u₂.im)
  obtain ⟨_,ad⟩ := m.1 (u₁.re * u₂.im)
  obtain ⟨_,bc⟩ := m.1 (u₁.im * u₂.re)
  obtain ⟨_,scaled⟩ := m.1 (δ.d * (u₁.im * u₂.im))
  obtain ⟨_,adr⟩ := p.product (ge_fixed m ad).1 (product_axes rr).1
  obtain ⟨_,bcr⟩ := p.product (ge_fixed m bc).1 (product_axes rr).1
  have diag := product_rectangle p ab br dr (ge_times m xb yd bd) rr
    (ab (ge_times m da bd scaled))
  have cross₁ := commute_reassociate p (ge_times m xa yd ad) dr adr
  have cross₂ := ab (commute_reassociate p (ab (ge_times m xb yc bc)) br bcr)
  exact ge_quad_product p sumx sumy (ge_times m xa yc ac) diag cross₁ cross₂
    (ge_plus m ac scaled za) (p.right_dist (ge_plus m ad bc zb) adr bcr fr) sumz

/-- The extension preserves every old value and sends the distinguished
    quadratic generator to r. Its sign plays no role in this construction. -/
theorem ge_quadratic (s : Start Q e f o) (m : ge_map Q e f o P)
    (t : Ordered.Total G) (D : Ordered.Rad G) (da : P D.d a)
    (rr : Times Q e f r r a) (ar : Adjoint Q e f r r) :
    ∃ T : Ordered.Ext t D → X → Prop, ge_map Q e f o T ∧
      T (Ordered.Ext.mk Base.zero Base.one) r ∧
      ∀ b x, P b x → T ((Ordered.emb t D).send b) x := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  have lift (b : G) (x : X) (bx : P b x) :
      ge_quad_eval Q e f r P t D ((Ordered.emb t D).send b) x :=
    ⟨x,o,o,bx,ge_zero m,p.times_zero_left ar.1,g.plus_zero (ge_fixed m bx).1 p.origin⟩
  refine ⟨ge_quad_eval Q e f r P t D,?_,
    ⟨o,e,r,ge_zero m,ge_one m,p.unit_left ar.1,
      g.commute p.origin (g.plus_zero ar.1 p.origin)⟩,lift⟩
  refine ⟨?_,?_,?_,lift _ _ (ge_zero m),lift _ _ (ge_one m),
    fun h k i => ge_quad_add p m h k i,fun h k i => ge_quad_mul s m da rr h k i⟩
  · intro u
    obtain ⟨x,xu⟩ := m.1 u.re
    obtain ⟨y,yu⟩ := m.1 u.im
    obtain ⟨z,yr⟩ := p.product (ge_fixed m yu).1 ar.1
    obtain ⟨w,sum⟩ := g.sum_exists p.origin (ge_fixed m xu).1 (product_axis yr)
    exact ⟨w,x,y,z,xu,yu,yr,sum⟩
  · rintro u x y ⟨_,_,_,xa,xb,br,xs⟩ ⟨_,_,_,ya,yb,dr,ys⟩
    obtain rfl := ge_single m xa ya
    obtain rfl := ge_single m xb yb
    obtain rfl := p.incidence.rays.single br dr
    exact p.incidence.single p.moves xs ys
  rintro u x ⟨_,_,_,xa,xb,br,xs⟩
  have c := (ge_fixed m xb).product p ar br (cx_ab s br)
  exact (ge_fixed m xa).add p c xs xs

#print axioms ge_quad_product
#print axioms ge_quad_eval
#print axioms ge_quad_add
#print axioms ge_quad_mul
#print axioms ge_quadratic
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
