import ReturnCorPlaneGraph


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

/-- A chosen phase image determines the entire generated-axis comparison.
    On the fixed scalars this follows from uniqueness of the arithmetic graph. -/
theorem cor_axes_oriented (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O)
    (ph : AxialPhase Q e f o i) (pk : AxialPhase R E F O I)
    (m : ge_match Q e f o R E F O T) (w : cor_plane_axes Q e f o R E F O W)
    (ii : W i I) (x : X) (y : Y) : W x y ↔ cx_lift Q e f i R E F I T x y := by
  have q := t.1.spine
  have fixed {a b} (u : T a b) : W a b :=
    ((ge_match_agreement h s t m (cor_axes_fixed h s k t w) a b).mp u).1
  have into {a b} (u : cx_lift Q e f i R E F I T a b) : W a b := by
    obtain ⟨_,_,_,_,v,v',aa,bb⟩ := u
    obtain ⟨l,ib,add⟩ := v.value
    obtain ⟨r,ib',add'⟩ := v'.value
    have wa := fixed aa
    have wb := fixed bb
    have cl := (idc_closed Q e f o).2.2.2.1 (w.1.1 ii).1.1 (w.1.1 wb).1.1 ib
    obtain ⟨_,wl⟩ := w.1.2.1 l ⟨cl,product_axis ib⟩
    have eq := q.incidence.rays.single ((w.1.2.2.2.2 ii wb wl).mp ib) ib'
    have ca := (idc_closed Q e f o).2.1 (w.1.1 wa).1.1 cl add
    obtain ⟨_,wt⟩ := w.1.2.1 a ⟨ca,v.radial⟩
    exact q.incidence.single q.moves ((w.1.2.2.2.1 wa (eq ▸ wl : W l r) wt).mp add) add' ▸ wt
  refine ⟨?_,into⟩
  intro xy
  obtain ⟨_,u⟩ := (cor_axes_lift h s k t ph pk m).1.2.1 x (w.1.1 xy).1
  exact cor_axes_single h s k t w (into u) xy ▸ u

theorem cor_axes_phase (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O) (ph : AxialPhase Q e f o i)
    (w : cor_plane_axes Q e f o R E F O W) :
    ∃ I, W i I ∧ AxialPhase R E F O I := by
  have ci := (gp_marks s ph (idc_closed Q e f o)).2
  obtain ⟨I,ii⟩ := w.1.2.1 i ⟨ci,(cx_live s.1.spine ph).1⟩
  obtain ⟨ee,oo⟩ := cor_axes_marks h s k t w
  obtain ⟨j,ij,mul,add⟩ := ph
  obtain ⟨J,jj⟩ := w.1.2.1 j ⟨(idc_closed Q e f o).2.2.1 ci add,ij.1⟩
  exact ⟨I,ii,J,(w.2 ii jj).mp ij,(w.1.2.2.2.2 ii jj ee).mp mul,
    (w.1.2.2.2.1 ii jj oo).mp add⟩

theorem cor_axes_label (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O) (w : cor_plane_axes Q e f o R E F O W)
    (rx : Radial Q e x) (ry : Radial R E x') :
    gp_grid Q e f R E F W x x' ↔ W x x' := by
  have p := s.1.spine
  have q := t.1.spine
  have g := p.incidence.axis p.origin rx
  have j := q.incidence.axis q.origin ry
  constructor
  · rintro ⟨a,b,c,d,u,v,r,_⟩
    have eq := (p.incidence.coords p.moves u g (fun _ => Iff.rfl)).1
    have eq' := (q.incidence.coords q.moves v j (fun _ => Iff.rfl)).1
    exact eq ▸ eq' ▸ r
  exact fun a => ⟨x,o,x',O,g,j,a,(cor_axes_marks h s k t w).2⟩

/-- Exactly two scalar comparisons on the generated axes. Each induces
    the bridge of cor_axes_graph. The two bridges already disagree on
    a generated point, even when both ambient planes are larger. -/
theorem cor_axes_two (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O) (m : ge_match Q e f o R E F O T) :
    ∃ (A B : X → Y → Prop), cor_plane_axes Q e f o R E F O A ∧ cor_plane_axes Q e f o R E F O B ∧
      (∀ {x y}, T x y → A x y ∧ B x y) ∧
      (∃ i I J, AxialPhase Q e f o i ∧ AxialPhase R E F O I ∧ AxialPhase R E F O J ∧
        I ≠ J ∧ Plus R E F I J O ∧ A i I ∧ B i J ∧
        gp_grid Q e f R E F A i I ∧ gp_grid Q e f R E F B i J ∧ ¬ gp_grid Q e f R E F B i I) ∧
      ∀ W, cor_plane_axes Q e f o R E F O W →
        (∀ x y, W x y ↔ A x y) ∨ (∀ x y, W x y ↔ B x y) := by
  obtain ⟨i,ph⟩ := cx_phase h s
  obtain ⟨I,pk⟩ := cx_phase k t
  obtain ⟨J,ne,ij,pj,all⟩ := cx_phases t pk
  have a := cor_axes_lift h s k t ph pk m
  have b := cor_axes_lift h s k t ph pj m
  have ai := gp_lift_phase s t ph pk m
  have bj := gp_lift_phase s t ph pj m
  have ri := (cx_live s.1.spine ph).1
  have rk := (cx_live t.1.spine pk).1
  have rj := (cx_live t.1.spine pj).1
  refine ⟨_,_,a,b,fun x => ⟨gp_lift_includes s t ph pk m x,gp_lift_includes s t ph pj m x⟩,
    ⟨i,I,J,ph,pk,pj,ne,ij,ai,bj,(cor_axes_label h s k t a ri rk).mpr ai,
      (cor_axes_label h s k t b ri rj).mpr bj,
      fun bi => ne (cor_axes_single h s k t b ((cor_axes_label h s k t b ri rk).mp bi) bj)⟩,?_⟩
  intro W w
  obtain ⟨K,ik,phase⟩ := cor_axes_phase h s k t ph w
  rcases all K phase with eq|eq
  · exact .inl (cor_axes_oriented h s k t ph pk m w (eq ▸ ik))
  exact .inr (cor_axes_oriented h s k t ph pj m w (eq ▸ ik))

/-- For an exhaustive source the constructed comparison is defined on the
    whole scalar line, providing the premise of gp_rigid_two and idc_minimal. -/
theorem cor_gp_exists (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O) (m : ge_match Q e f o R E F O T)
    (gen : ge_exhaustive Q e f o) : ∃ W, gp_axis Q e f R E F W := by
  obtain ⟨_,ph⟩ := cx_phase h s
  obtain ⟨_,pk⟩ := cx_phase k t
  exact ⟨_,gp_lift_start s t ph pk gen m⟩

#print axioms cor_axes_oriented
#print axioms cor_axes_phase
#print axioms cor_axes_label
#print axioms cor_axes_two
#print axioms cor_gp_exists
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

