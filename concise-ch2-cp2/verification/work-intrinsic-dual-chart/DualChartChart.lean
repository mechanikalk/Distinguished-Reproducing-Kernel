import DualChartTransfer
import DualChartOperators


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

/-- The two diagonal readings and three mixed readings use the negative
    form on the open ball. Auxiliary points in the triple are interior too. -/
def dc_five (Q : X → X → Prop) (e u v a b j k l : X) :=
  UnitInterior Q u ∧ UnitInterior Q v ∧ Dual Q e false u u a ∧
    Dual Q e false v v b ∧ dc_probe Q e u v j k l

/-- These are conclusions about a chart on the original names. -/
def dc_chart (K : X → X → X → Prop) (e : X) :=
  let Q := Links K
  (∀ x, ∃ u, dc_map Q e x u) ∧
  (∀ u, UnitInterior Q u ↔ ∃ x, dc_map Q e x u) ∧
  (∀ x y u v, dc_map Q e x u → dc_map Q e y v → (SameRow Q x y ↔ SameRow Q u v)) ∧
  (∀ x u, dc_map Q e x u → ∀ z, K x x z ↔ Dual Q e false u u z) ∧
  (∀ u v, UnitInterior Q u → UnitInterior Q v → ∃ a b j k l, dc_five Q e u v a b j k l) ∧
  ∀ x y u v, dc_map Q e x u → dc_map Q e y v → ∀ a b j k l, dc_five Q e u v a b j k l →
    ∀ z, K x y z ↔ dc_decode Q e a b j k l z

variable {Y : Type} {R : Y → Y → Prop} {G : X → Y → Prop}
variable {E F O A B C J L P U V W : Y}

theorem dc_five_map (p : DistinctAxis Q e) (s : DistinctAxis R E) (d : Bridge Q R G)
    (de : G e E) (sym : ∀ x y, Q x y → Q y x)
    (du : G u U) (dv : G v V) (da : G a A) (db : G b B) (dj : G j J) (dk : G k C) (dl : G l W) :
    dc_five Q e u v a b j k l ↔ dc_five R E U V A B J C W := by
  refine and_congr (dc_interior_map d sym du) (and_congr (dc_interior_map d sym dv) ?_)
  refine and_congr (ir_carry_dual p s d de false du du da) ?_
  exact and_congr (ir_carry_dual p s d de false dv dv db)
    (dc_probe_map p s d de sym du dv dj dk dl)

theorem dc_five_exists (r : ReturnsAt K e f o)
    (iu : UnitInterior (Links K) u) (iv : UnitInterior (Links K) v) :
    ∃ a b j k l, dc_five (Links K) e u v a b j k l := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  obtain ⟨a,_,ua,_⟩ := Polar.dual_value p anc ab false u u
  obtain ⟨b,_,vb,_⟩ := Polar.dual_value p anc ab false v v
  obtain ⟨j,k,l,pr⟩ := dc_probe_exists r iu v
  exact ⟨a,b,j,k,l,iu,iv,ua,vb,pr⟩

/-- Pass the entire statement back across the bridge, including its
    universal quantifier over all five readings. -/
theorem dc_return (h : ir_table K) :
    ∃ e o, ConstantRow K o e ∧ (∀ x z, ConstantRow K x z → z=e) ∧ dc_chart K e := by
  obtain ⟨e,o,Y,L,G,E,F,O,row,_,only,d,de,_,carry,p,s,r,hist⟩ := rg_view h
  have sym := dc_sym (K:=K)
  refine ⟨e,o,row,only,?_,?_,?_,?_,?_,?_⟩
  · intro x
    obtain ⟨_,dx⟩ := d.left x
    exact (ir_carry_exists d fun du => dc_map_bridge p s d de dx du).mpr
      (((dc_products r).mp hist).2 _)
  · intro u
    obtain ⟨_,du⟩ := d.left u
    apply (dc_interior_map d sym du).trans
    apply Iff.trans _ (ir_carry_exists d fun dx => dc_map_bridge p s d de dx du).symm
    exact ⟨dc_onto r hist,fun ⟨_,g⟩ => (dc_image r g).1⟩
  · intro x y u v g m
    obtain ⟨_,dx⟩ := d.left x
    obtain ⟨_,dy⟩ := d.left y
    obtain ⟨_,du⟩ := d.left u
    obtain ⟨_,dv⟩ := d.left v
    exact (ir_push_row d dx dy).trans ((dc_unique r ((dc_map_bridge p s d de dx du).mp g)
      ((dc_map_bridge p s d de dy dv).mp m)).trans (ir_push_row d du dv).symm)
  · intro x u g z
    obtain ⟨_,dx⟩ := d.left x
    obtain ⟨_,du⟩ := d.left u
    obtain ⟨_,dz⟩ := d.left z
    exact (carry dx dx dz).trans (((dc_image r ((dc_map_bridge p s d de dx du).mp g)).2 _).trans
      (ir_carry_dual p s d de false du du dz).symm)
  · intro u v iu iv
    obtain ⟨_,du⟩ := d.left u
    obtain ⟨_,dv⟩ := d.left v
    exact (ir_carry_exists d fun da => ir_carry_exists d fun db => ir_carry_exists d fun dj =>
      ir_carry_exists d fun dk => ir_carry_exists d fun dl =>
      dc_five_map p s d de sym du dv da db dj dk dl).mpr
      (dc_five_exists r ((dc_interior_map d sym du).mp iu) ((dc_interior_map d sym dv).mp iv))
  intro x y u v g m a b j k l data z
  obtain ⟨_,dx⟩ := d.left x
  obtain ⟨_,dy⟩ := d.left y
  obtain ⟨_,du⟩ := d.left u
  obtain ⟨_,dv⟩ := d.left v
  obtain ⟨_,da⟩ := d.left a
  obtain ⟨_,db⟩ := d.left b
  obtain ⟨_,dj⟩ := d.left j
  obtain ⟨_,dk⟩ := d.left k
  obtain ⟨_,dl⟩ := d.left l
  obtain ⟨_,dz⟩ := d.left z
  obtain ⟨_,_,ua,vb,pr⟩ := (dc_five_map p s d de sym du dv da db dj dk dl).mp data
  exact (carry dx dy dz).trans ((dc_decode_iff r ((dc_map_bridge p s d de dx du).mp g)
    ((dc_map_bridge p s d de dy dv).mp m) ua vb pr).trans
      (dc_decode_map p s d de da db dj dk dl dz).symm)

#print axioms dc_five
#print axioms dc_chart
#print axioms dc_five_map
#print axioms dc_five_exists
#print axioms dc_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
