import ReturnCorPlaneAxis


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

variable {W : X → Y → Prop}

theorem cor_axes_left (h : rf_law Q e o) (s : Start Q e f o)
    (t : Start R E F O) (w : cor_plane_axes Q e f o R E F O W)
    (x : X) : idc_core Q e f o x ↔ ∃ y, gp_grid Q e f R E F W x y := by
  constructor
  · intro u
    obtain ⟨i,ph⟩ := cx_phase h s
    obtain ⟨a,b,g,ca,cb⟩ := (cor_cp_point h s ph x).mp u
    obtain ⟨a',aa⟩ := w.1.2.1 a (cor_cp_coeff s ph ca)
    obtain ⟨b',bb⟩ := w.1.2.1 b (cor_cp_coeff s ph cb)
    have q := t.1.spine
    obtain ⟨y,j⟩ := q.incidence.make q.moves (w.1.1 aa).2.2 (w.1.1 bb).2.2
    exact ⟨y,a,b,a',b',g,j,aa,bb⟩
  rintro ⟨_,_,_,_,_,g,_,aa,bb⟩
  exact (idc_closed Q e f o).2.2.2.2.2.2 (w.1.1 aa).1.1 (w.1.1 bb).1.1 g

theorem cor_axes_right (s : Start Q e f o) (k : rf_law R E O)
    (t : Start R E F O) (w : cor_plane_axes Q e f o R E F O W)
    (y : Y) : idc_core R E F O y ↔ ∃ x, gp_grid Q e f R E F W x y := by
  have v : cor_plane_axes R E F O Q e f o (Reverse W) :=
    ⟨cx_reverse w.1,fun a b => (w.2 a b).symm⟩
  apply (cor_axes_left k t s v y).trans
  constructor
  · rintro ⟨x,c,d,a,b,j,g,aa,bb⟩
    exact ⟨x,a,b,c,d,g,j,aa,bb⟩
  rintro ⟨x,a,b,c,d,g,j,aa,bb⟩
  exact ⟨x,c,d,a,b,j,g,aa,bb⟩

/-- Transport the full pairing through the restricted scalar comparison. -/
theorem cor_axes_values (h : rf_law Q e o) (s : Start Q e f o)
    (t : Start R E F O) (w : cor_plane_axes Q e f o R E F O W)
    (u : gp_grid Q e f R E F W x x') (v : gp_grid Q e f R E F W y y') :
    ∃ z z', W z z' ∧ Projective.pairing Q e x y z ∧ Projective.pairing R E x' y' z' := by
  obtain ⟨_,ph⟩ := cx_phase h s
  have p := s.1.spine
  have c := idc_closed Q e f o
  have star {a : X} {u : Y} (aw : W a u) : ∃ b, Adjoint Q e f a b ∧ ∃ v, W b v := by
    obtain ⟨ca,ra⟩ := (w.1.1 aw).1
    obtain ⟨b,ab⟩ := adjoint_exists p ra
    have cb := cor_cp_star s ph (cor_cp_axis s ra ((cor_cp_point h s ph _).mp ca)) ab
    exact ⟨b,ab,w.1.2.1 b (cor_cp_coeff s ph cb)⟩
  have mul {a b : X} {u v : Y} (aw : W a u) (bw : W b v) :
      ∃ z, Times Q e f a b z ∧ ∃ r, W z r := by
    obtain ⟨ca,ra⟩ := (w.1.1 aw).1
    obtain ⟨cb,rb⟩ := (w.1.1 bw).1
    obtain ⟨z,ab⟩ := p.product ra rb
    exact ⟨z,ab,w.1.2.1 z ⟨c.2.2.2.1 ca cb ab,product_axis ab⟩⟩
  obtain ⟨_,_,_,_,g,g',aa,bb⟩ := u
  obtain ⟨_,_,_,_,j,j',cc,dd⟩ := v
  obtain ⟨_,ci,_,ii⟩ := star cc
  obtain ⟨_,dl,_,ll⟩ := star dd
  obtain ⟨_,ai,_,uu⟩ := mul aa ii
  obtain ⟨_,bl,_,vv⟩ := mul bb ll
  obtain ⟨z,sum⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin
    (product_axis ai) (product_axis bl)
  obtain ⟨z',zz⟩ := w.1.2.1 z ⟨c.2.1 (w.1.1 uu).1.1 (w.1.1 vv).1.1 sum,sum.1⟩
  exact ⟨z,z',zz,pair_grid p g j ci dl ai bl sum,
    pair_grid t.1.spine g' j' ((w.2 cc ii).mp ci) ((w.2 dd ll).mp dl)
      ((w.1.2.2.2.2 aa ii uu).mp ai) ((w.1.2.2.2.2 bb ll vv).mp bl)
      ((w.1.2.2.2.1 uu vv zz).mp sum)⟩

theorem cor_axes_edge (h : rf_law Q e o) (s : Start Q e f o) (k : rf_law R E O)
    (t : Start R E F O) (w : cor_plane_axes Q e f o R E F O W)
    (u : gp_grid Q e f R E F W x x') (v : gp_grid Q e f R E F W y y') : Q x y ↔ R x' y' := by
  obtain ⟨_,_,a,b,c⟩ := cor_axes_values h s t w u v
  obtain ⟨ee,oo⟩ := cor_axes_marks h s k t w
  have l := (pair_hit s.1.spine b).trans (gp_grid_contact s b.1)
  have r := (pair_hit t.1.spine c).trans (gp_grid_contact t c.1)
  exact l.trans ((w.1.2.2.2.1 ee a oo).trans r.symm)

/-- The graph lives on the original labels, covers exactly the two
    intersection predicates and gives a unit-preserving incidence bridge
    on their literal restrictions. -/
theorem cor_axes_graph (h : rf_law Q e o) (s : Start Q e f o) (k : rf_law R E O)
    (t : Start R E F O) (w : cor_plane_axes Q e f o R E F O W) :
    let G := gp_grid Q e f R E F W
    (∀ x, idc_core Q e f o x ↔ ∃ y, G x y) ∧ (∀ y, idc_core R E F O y ↔ ∃ x, G x y) ∧
    G e E ∧ (∀ {x y a b}, G x a → G y b → (Q x y ↔ R a b)) ∧
    Bridge (idc_rel Q (idc_core Q e f o)) (idc_rel R (idc_core R E F O))
      (fun x y => G x.val y.val) := by
  have left := cor_axes_left h s t w
  have right := cor_axes_right s k t w
  obtain ⟨ee,oo⟩ := cor_axes_marks h s k t w
  have p := s.1.spine
  have q := t.1.spine
  refine ⟨left,right,⟨e,o,E,O,p.incidence.axis p.origin (.inl rfl),
    q.incidence.axis q.origin (.inl rfl),ee,oo⟩,fun a b => cor_axes_edge h s k t w a b,
    ⟨?_,?_,fun a b => cor_axes_edge (Q:=Q) (R:=R) h s k t w a b⟩⟩
  · intro x
    obtain ⟨y,g⟩ := (left x.val).mp x.property
    exact ⟨⟨y,(right y).mpr ⟨x.val,g⟩⟩,g⟩
  intro y
  obtain ⟨x,g⟩ := (right y.val).mp y.property
  exact ⟨⟨x,(left x).mpr ⟨y.val,g⟩⟩,g⟩

#print axioms cor_axes_left
#print axioms cor_axes_right
#print axioms cor_axes_values
#print axioms cor_axes_edge
#print axioms cor_axes_graph
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

