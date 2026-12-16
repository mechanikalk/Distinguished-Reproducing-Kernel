import ReturnPhaseLabChart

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

/-- Only one ordered pair of motions varies. Its mate, run backwards
and then followed by the fixed P, gives the other path. Compare the
two orders just at the reference and allow repeated names. -/
def phl_read (Q : X → X → Prop) (e : X) (P : X → X → Prop) :=
  ∀ A B, sc_pair Q A B →
    let T := Chain (Reverse B) P
    ∃ u v, Chain T A e u ∧ Chain A T e v ∧ SameRow Q u v

theorem phl_contact (g : uc_process Q e o G) (h : sc_pair Q P J) :
    phl_read Q e P := by
  intro A B m
  have t := sc_join (rb_shift_back (sc_swap g.1.1 m)) h
  obtain ⟨u,eu⟩ := (sc_join t m).1.1 e
  obtain ⟨v,ev⟩ := (sc_join m t).1.1 e
  exact ⟨u,v,eu,ev,uc_pairs g m t eu ev⟩

/-- An existential agreement at e gives a definite scalar identity
even if the two paths chose different names. -/
theorem phl_paths (d : Bridge Q R F) (de : F e E)
    (sep : ∀ a b, SameRow R a b → a=b) (p : Spine R E I O)
    (m : sc_pair Q A B) (s : sc_pair Q T V)
    {r t : Y} (dx : F x r) (dy : F y t) (ex : A e x) (ey : T e y)
    (ans : ∃ u v, Chain T A e u ∧ Chain A T e v ∧ SameRow Q u v) :
    CommutesAt R E I r t := by
  obtain ⟨u,v,⟨b,eb,bu⟩,⟨a,ea,av⟩,row⟩ := ans
  obtain ⟨l,dl⟩ := d.left a
  obtain ⟨k,dk⟩ := d.left b
  obtain ⟨w,dw⟩ := d.left u
  obtain ⟨z,dz⟩ := d.left v
  have hl := sep _ _ ((ir_push_row d dx dl).mp (sc_row m ex ea))
  subst r
  have hk := sep _ _ ((ir_push_row d dy dk).mp (sc_row s ey eb))
  subst t
  have hw := sep _ _ ((ir_push_row d dw dz).mp row)
  subst z
  have mx : ir_push F A E l := ⟨_,_,de,dl,ea⟩
  have sy : ir_push F T E k := ⟨_,_,de,dk,eb⟩
  have r1 := (p.aligned_axis _).mp ((ir_pair d m).1.aligned mx)
  have r2 := (p.aligned_axis _).mp ((ir_pair d s).1.aligned sy)
  exact ⟨_,sc_product p (ir_pair d m) mx r2 ⟨_,_,dk,dw,bu⟩,
    sc_product p (ir_pair d s) sy r1 ⟨_,_,dl,dz,av⟩⟩

/-- The reversed mate reads the adjoint. Pull each nonzero scalar back
to one motion, with the zero case handled by absorption. -/
theorem phl_scalar (g : uc_base Q e o G) (d : Bridge Q R F)
    (de : F e E) (dz : F o O) (sep : ∀ a b, SameRow R a b → a=b)
    (p : Spine R E I O) (anc : Anchor R E) (h : sc_pair Q P J)
    {r : Y} (di : F i r) (ei : P e i) (test : phl_read Q e P) :
    phl_cycle R E I r := by
  intro x y u xy iy
  obtain ⟨a,da,_,ra⟩ := d.flip.ray de xy.radial
  rcases ct_partner (uc_initial g) ra with rfl|⟨A,B,m,ea⟩
  · obtain rfl := sep _ _ (d.same_row da dz)
    exact ⟨_,p.times_zero_left (product_axis iy),p.times_zero_right (product_axis iy)⟩
  obtain ⟨b,be⟩ := m.2.1.2.1 e
  obtain ⟨k,dk⟩ := d.left b
  obtain ⟨c,bc⟩ := h.1.1 b
  obtain ⟨l,dl⟩ := d.left c
  have ex : ir_push F A E x := ⟨_,_,de,da,ea⟩
  have ye : ir_push F B k E := ⟨_,_,dk,de,be⟩
  obtain rfl := adjoint_unique p xy (rs_adjoint p anc (ir_pair d m) ex ye)
  have er : ir_push F P E r := ⟨_,_,de,di,ei⟩
  obtain rfl := p.incidence.rays.single iy
    (sc_product p (ir_pair d h) er xy.1 ⟨_,_,dk,dl,bc⟩)
  exact phl_paths d de sep p m (sc_join (rb_shift_back (sc_swap g.1 m)) h)
    da dl ea ⟨b,be,bc⟩ (test A B m)

/-- Any one paired motion whose forward and reversed partner readings
differ suffices. Neither centrality nor a quarter-turn is assumed. -/
theorem phl_raw (g : uc_base Q e o G) (h : sc_pair Q P J)
    (ei : P e i) (je : J j e) (ne : ¬ SameRow Q i j) :
    uc_process Q e o G ↔ phl_read Q e P := by
  refine ⟨fun u => phl_contact u h,?_⟩
  intro test
  obtain ⟨Y,R,F,E,I,O,d,sep,_,de,dz,p,anc⟩ := uc_plane g
  obtain ⟨r,di⟩ := d.left i
  obtain ⟨s,dj⟩ := d.left j
  have ij : Adjoint R E I r s := rs_adjoint p anc (ir_pair d h)
    ⟨_,_,de,di,ei⟩ ⟨_,_,dj,de,je⟩
  have rs : r ≠ s := by
    intro eq
    subst s
    exact ne ((ir_push_row d di dj).mpr (fun _ => Iff.rfl))
  refine uc_edges.mpr ⟨g,(uc_chart_iff g d de dz sep p anc).mpr ?_⟩
  exact fun t => (phl_iff p ij rs).mp
    (phl_scalar g d de dz sep p anc h di ei test) t

#print axioms phl_read
#print axioms phl_contact
#print axioms phl_paths
#print axioms phl_scalar
#print axioms phl_raw
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
