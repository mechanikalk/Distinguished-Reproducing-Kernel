import ReturnUnitChart
import ReturnUnitMixed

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

/-- Only the transverse turn is tested by running return trials.
For the simultaneous motions the only test concerns two of them
together and a single common incidence. -/
def uc_process (Q : X → X → Prop) (e o : X) (M : X → X → Prop) :=
  uc_base Q e o M ∧
    ∀ D H, sc_pair Q D D → sc_pair Q H H → co_overlap Q D H

theorem uc_units (g : uc_process Q e o G) :
    ∀ D H, sc_pair Q D D → sc_pair Q H H → rs_natural Q D H := by
  intro D H d h
  have st := uc_stage g.1
  obtain ⟨_,_,_,_,_,trial⟩ := g.1.2.2.2.2
  have out := co_outside st.1 trial (mt_ne g.1.2.1 (g.1.2.2.1 e (.inl rfl)))
  intro x y u v t xu xy yt uv
  exact co_natural st.1 st.2.1 (ex_live_e st.1 g.1.2.1) st.2.2.2.2 out
    g.1.2.2.2.1 ⟨d.1.1,d.1.2.1,fun a b => d.2.2 a b⟩ h (g.2 D H d h) xu xy yt uv

theorem uc_transfer (d : Bridge Q R F)
    (test : ∀ D M, sc_pair Q D D → sc_pair Q M M → rs_natural Q D M) :
    ∀ D M, sc_pair R D D → sc_pair R M M → rs_natural R D M := by
  intro D M h m x y u v t xu xy yt uv
  obtain ⟨a,ax⟩ := d.right x
  obtain ⟨b,by'⟩ := d.right y
  obtain ⟨c,cu⟩ := d.right u
  obtain ⟨i,iv⟩ := d.right v
  obtain ⟨j,jt⟩ := d.right t
  exact (ir_push_row d jt iv).mp (test _ _ (ir_pair d.flip h) (ir_pair d.flip m)
    (x:=a) (y:=b) (u:=c) ⟨_,_,ax,cu,xu⟩ ⟨_,_,ax,by',xy⟩ ⟨_,_,by',jt,yt⟩ ⟨_,_,cu,iv,uv⟩)

/-- The recovered scalar multiplication commutes on any separated
presentation of the same geometry. -/
theorem uc_scalar (g : uc_process Q e o G) (d : Bridge Q R F)
    (de : F e E) (dz : F o O) (sep : ∀ a b, SameRow R a b → a=b)
    (p : Spine R E I O) (anc : Anchor R E) : Abelian R E I :=
  uc_commute p anc (rs_orbit_map d de dz sep (uc_initial g.1)) sep
    (fun _ r => uc_roots g.1 d de dz sep p r) (uc_transfer d (uc_units g))


/-- On a chart, compare the products at E and propagate equality of
those readings without building a kernel or a returned table. -/
theorem uc_order (p : Spine Q e f o) (ax : ct_axis Q e o) (ab : Abelian Q e f)
    (d : sc_pair Q D T) (h : sc_pair Q H J) : rs_natural Q D H := by
  obtain ⟨a,ea⟩ := d.1.1 e
  obtain ⟨b,eb⟩ := h.1.1 e
  obtain ⟨u,bu⟩ := d.1.1 b
  obtain ⟨v,av⟩ := h.1.1 a
  have ra := (p.aligned_axis _).mp (d.1.aligned ea)
  have rb := (p.aligned_axis _).mp (h.1.aligned eb)
  obtain rfl := p.incidence.rays.single (ab (sc_product p d ea rb bu)) (sc_product p h eb ra av)
  have ne : e≠o := fun eq => p.unit (eq.symm ▸ p.origin)
  intro x y r s t xr xy yt rs
  exact ct_faithful (fun _ _ => p.symmetric) p.unit ne ax (sc_join h d) (sc_join d h)
    ⟨b,eb,bu⟩ ⟨a,ea,av⟩ (fun _ => Iff.rfl) ⟨y,xy,yt⟩ ⟨r,xr,rs⟩

/-- Pull the equality of product orders back to the original rows. -/
theorem uc_pull (g : uc_base Q e o G) (b : Bridge Q R F)
    (de : F e E) (dz : F o O) (sep : ∀ a c, SameRow R a c → a=c)
    (p : Spine R E I O) (ab : Abelian R E I)
    (d : sc_pair Q D T) (h : sc_pair Q H J) : rs_natural Q D H := by
  have ax := rs_orbit_map b de dz sep (uc_initial g)
  intro x y u v t xu xy yt uv
  obtain ⟨a,xa⟩ := b.left x
  obtain ⟨l,yl⟩ := b.left y
  obtain ⟨c,uc⟩ := b.left u
  obtain ⟨w,vw⟩ := b.left v
  obtain ⟨z,tz⟩ := b.left t
  exact (ir_push_row b tz vw).mpr
    (uc_order p ax ab (ir_pair b d) (ir_pair b h)
      (x:=a) (y:=l) (u:=c) ⟨_,_,xa,uc,xu⟩ ⟨_,_,xa,yl,xy⟩
        ⟨_,_,yl,tz,yt⟩ ⟨_,_,uc,vw,uv⟩)

#print axioms uc_process
#print axioms uc_units
#print axioms uc_transfer
#print axioms uc_scalar
#print axioms uc_order
#print axioms uc_pull
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
