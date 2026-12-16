import ReturnFrameMarks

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

/-- A contact at the reference is enough for any point meeting an
occupied probe on its axis to admit a turn. -/
theorem lc_touch (sym : ∀ x y, Q x y → Q y x)
    (loc : ∀ x, Q x e → ∃ a D, Bridge Q Q D ∧ D x a ∧ ∃ H J, sc_pair Q H J ∧ H e a)
    (p : sc_pair Q P T) (et : P e t) (yt : Q y t) :
    ∃ b D, Bridge Q Q D ∧ D y b ∧ Aligned Q e b := by
  obtain ⟨x,xy⟩ := p.2.1.2.1 y
  have xe := sym _ _ ((p.2.2 et xy).mpr (sym _ _ yt))
  obtain ⟨a,D,d,xa,_,_,m,ea⟩ := loc x xe
  obtain ⟨b,yb⟩ := d.left y
  have ab := (ir_aligned d xa yb).mp (p.2.1.aligned xy)
  exact ⟨b,D,d,yb,total_aligned_flip ((m.1.2.2 ea b).mpr (total_aligned_flip ab))⟩

/-- Under full coverage a failure to turn y would exclude every
shared neighbour with e. That makes y itself radial, a contradiction. -/
theorem lc_weak (sym : ∀ x y, Q x y → Q y x)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (loc : ∀ x, Q x e → ∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a ∧ a≠o)
    (y : X) : ¬¬ ∃ b D, Bridge Q Q D ∧ D y b ∧ Aligned Q e b := by
  have src (x : X) (xe : Q x e) :
      ∃ a D, Bridge Q Q D ∧ D x a ∧ ∃ H J, sc_pair Q H J ∧ H e a := by
    obtain ⟨a,D,d,xa,ea,_⟩ := loc _ xe
    exact ⟨a,D,d,xa,ex_cover_axis axes ea⟩
  intro no
  apply no
  have r : Radial Q e y := by
    right
    rintro ⟨x,ex,yx⟩
    obtain ⟨a,D,d,xa,_,_,m,ea⟩ := src x (sym _ _ ex)
    obtain ⟨w,yw⟩ := d.left y
    obtain ⟨b,U,u,wb,eb⟩ := lc_touch sym src m ea ((d.edge yw xa).mp yx)
    exact no ⟨_,_,rr_compose d u,⟨w,yw,wb⟩,eb⟩
  exact ⟨y,Eq,⟨fun x => ⟨x,rfl⟩,fun x => ⟨x,rfl⟩,by rintro _ _ _ _ rfl rfl; exact Iff.rfl⟩,
    rfl,y,r,fun _ => Iff.rfl⟩

/-- Moving just one point onto the axis suffices to move along
that point's line by a paired symmetry. -/
theorem lc_orbit
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (turn : ∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a)
    (al : Aligned Q x y) : ∃ P R, sc_pair Q P R ∧ P x y := by
  obtain ⟨a,_,d,xa,ea⟩ := turn
  obtain ⟨b,yb⟩ := d.left y
  obtain ⟨_,_,m,u⟩ := ex_cover_axis axes ea
  have ab := four_aligned d xa yb al
  have eb := total_aligned_flip ((m.1.2.2 u b).mpr (total_aligned_flip ab))
  obtain ⟨_,_,n,v⟩ := ex_cover_axis axes eb
  exact ⟨_,_,ir_pair d.flip (sc_join (rb_shift_back m) n),a,b,xa,yb,e,u,v⟩

theorem lc_reverse (sym : ∀ x y, Q x y → Q y x)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (turn : ∀ x, ¬¬ ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (h : sx_quiet Q x y) : sx_quiet Q y x := by
  intro t rt xt
  apply turn y
  intro v
  obtain ⟨_,_,m,yt⟩ := lc_orbit axes v
    (show Aligned Q y t from ⟨t,rt,fun _ => Iff.rfl⟩)
  obtain ⟨b,bx⟩ := m.2.1.2.1 x
  obtain ⟨a,ra,row⟩ := total_aligned_flip (m.2.1.aligned bx)
  exact h a ra (sym _ _ ((row y).mpr (((sc_swap sym m).2.2 bx yt).mpr xt)))

theorem lc_along (sym : ∀ x y, Q x y → Q y x)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (turn : ∀ x, ¬¬ ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (xy : Aligned Q x y) (kx : sx_quiet Q k x) : sx_quiet Q k y := by
  intro t r yt
  apply turn x
  intro u
  obtain ⟨_,_,p,v⟩ := lc_orbit axes u xy
  obtain ⟨b,rb,xb⟩ := (rb_contact_move (e:=k) sym p v).mpr ⟨t,r,yt⟩
  exact kx b rb xb

theorem lc_common (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (turn : ∀ x, ¬¬ ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (quiet : sx_quiet Q e f)
    (off : ¬ Aligned Q e k) (ze : Q z e) (kz : sx_quiet Q k z)
    (dis : ∀ y, sx_quiet Q e y → sx_quiet Q k y → False) : False := by
  apply turn k
  intro h
  have nk : ¬ Origin Q k := by
    obtain ⟨_,_,d,ka,ea⟩ := h
    obtain ⟨_,_,m,u⟩ := ex_cover_axis axes ea
    exact fun t => ex_live_e sym step ((sc_origin m u).mpr ((d.origin ka).mp t))
  refine mt_intersect sym step quiet nk ?_ ?_ ze kz dis
  · intro t kt et
    obtain ⟨_,_,p,v⟩ := axes _ et
    exact off (total_aligned_flip ((p.1.2.2 v k).mpr ⟨t,kt,fun _ => Iff.rfl⟩))
  intro t kt w kw
  obtain ⟨_,_,p,v⟩ := lc_orbit axes h (show Aligned Q k t from ⟨t,kt,fun _ => Iff.rfl⟩)
  exact total_aligned_flip ((p.1.2.2 v w).mp
    (total_aligned_flip ⟨w,kw,fun _ => Iff.rfl⟩))

#print axioms lc_touch
#print axioms lc_weak
#print axioms lc_orbit
#print axioms lc_reverse
#print axioms lc_along
#print axioms lc_common
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

