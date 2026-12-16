import ReturnCoTest

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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

/-- The only order information used here concerns a simultaneous
symmetry against a paired motion. No square roots or phase are used. -/
theorem co_unit (p : Spine Q e f o) (anc : Anchor Q e) (ax : ct_axis Q e o)
    (sep : ∀ x y, SameRow Q x y → x=y)
    (test : ∀ D M N, sc_pair Q D D → sc_pair Q M N → rs_natural Q D M)
    (rt : Radial Q e t) (ua : UnitFactor Q e f a) : CommutesAt Q e f t a := by
  obtain ⟨D,d,ea⟩ := rs_common p anc ax ua
  rcases ct_partner ax rt with rfl|⟨M,N,m,et⟩
  · exact ⟨_,p.times_zero_left ua.radial,p.times_zero_right ua.radial⟩
  obtain ⟨y,ty⟩ := d.1.1 t
  obtain ⟨z,az⟩ := m.1.1 a
  obtain rfl := sep _ _ (test D M N d m ea et ty az)
  exact ⟨_,sc_product p m et ua.radial az,sc_product p d ea rt ty⟩

/-- Use the Cayley transform for skew terms. Commutation between
self-adjoint and skew terms centralizes traces. Recombine and halve. -/
theorem co_abelian (p : Spine Q e f o)
    (h : ∀ {t a}, Radial Q e t → UnitFactor Q e f a → CommutesAt Q e f t a) :
    Abelian Q e f := by
  have skew {t x y} (rt : Radial Q e t) (a : Adjoint Q e f x y) (s : Plus Q e f x y o) :
      CommutesAt Q e f t x :=
    skew_commute p rt (fun {i j} b m => h rt ⟨j,b,m⟩) a s
  have mixed : MixedCommute Q e f o := fun a k s => skew a.radial k s
  have ops := Seed.moves p.incidence p.moves
  intro t x y tx
  obtain ⟨rt,rx⟩ := product_axes tx
  obtain ⟨_,a⟩ := adjoint_exists p rx
  obtain ⟨_,tr⟩ := ops.sum_exists p.origin rx a.1
  obtain ⟨_,double⟩ := ops.sum_exists p.origin rx rx
  obtain ⟨_,_,bd,z,rest⟩ := skew_split p a tr double
  obtain ⟨_,v⟩ := p.product tr.1 rt
  have u := mixed_centre p mixed (a.add p (a.reverse p) tr (ops.commute p.origin tr)) v
  obtain ⟨_,tx',xt⟩ := skew_halve p rt double (skew_sum p rest ⟨_,u,v⟩ (skew rt bd z))
  exact p.incidence.rays.single tx' tx ▸ xt

theorem co_transfer (d : Bridge Q R F)
    (test : ∀ D M N, sc_pair Q D D → sc_pair Q M N → rs_natural Q D M) :
    ∀ D M N, sc_pair R D D → sc_pair R M N → rs_natural R D M := by
  intro D M N h m x y u v t xu xy yt uv
  obtain ⟨a,ax⟩ := d.right x
  obtain ⟨b,by'⟩ := d.right y
  obtain ⟨c,cu⟩ := d.right u
  obtain ⟨i,iv⟩ := d.right v
  obtain ⟨j,jt⟩ := d.right t
  exact (ir_push_row d jt iv).mp (test _ _ _ (ir_pair d.flip h) (ir_pair d.flip m)
    (x:=a) (y:=b) (u:=c) ⟨_,_,ax,cu,xu⟩ ⟨_,_,ax,by',xy⟩ ⟨_,_,by',jt,yt⟩ ⟨_,_,cu,iv,uv⟩)

#print axioms co_unit
#print axioms co_abelian
#print axioms co_transfer
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
