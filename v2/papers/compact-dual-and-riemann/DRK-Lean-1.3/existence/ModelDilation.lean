import NativeStepRay

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000

namespace Concise.NativeIncidenceDiagram

/-! ## NativeDiagramArea -/
section
open NativeIncidencePlane
variable {X : Type}

def Scale (Q : X → X → Prop) (e f a x y : X) : Prop :=
  Radial Q e a ∧ ∃ p q r s, Grid Q e f p q x ∧ Times Q e f a p r ∧
    Times Q e f a q s ∧ Grid Q e f r s y

def Area (Q : X → X → Prop) (e f x y z : X) : Prop :=
  ∃ a b c d r s, Grid Q e f a b x ∧ Grid Q e f c d y ∧
    Times Q e f a d r ∧ Times Q e f b c s ∧ Difference Q e f r s z

end

/-! ## NativePlaneLanguage -/
section
open NativeIncidencePlane (Radial)
variable {X : Type} (Q : X → X → Prop)

def Normal (d k : X) := ∀ z, Radial Q d z → ¬ Q z k

end

end Concise.NativeIncidenceDiagram

namespace Concise.NativeIncidenceDiagram.PencilMoves

/-! ## NativeLocalMetric -/
section
open NativeIncidencePlane (Radial Times)
variable {X : Type} {Q : X → X → Prop} {e f x y z : X}

theorem product_axis (h : Times Q e f x y z) : Radial Q e z := by
  obtain ⟨_,_,hg,_⟩ := h
  exact hg.2.1

end

/-! ## NativeLocalSpan -/
section
open NativeIncidencePlane (Times)
variable {X : Type} {Q : X → X → Prop} {e f x y z : X}

theorem cancel_factor (g : Rays Q e f) {u : X}
    (hx : ¬ NativeIncidencePlane.Origin Q x)
    (hy : Times Q e f x y u) (hz : Times Q e f x z u) : y=z := by
  obtain ⟨a,b,ha,hb,hr⟩ := hy
  obtain ⟨c,d,hc,hd,ht⟩ := hz
  obtain ⟨_,_,_,_,eq⟩ := g.sectionAt _ _ _ _ ha (fun h => hx h.1) hb.1
  exact (eq _ _ _ ha hb hr).trans (eq _ _ _ hc hd ht).symm

end

end Concise.NativeIncidenceDiagram.PencilMoves

namespace Concise.NativeIncidenceDiagram

/-! ## NativeReplayPencil -/
section
open NativeIncidencePlane (Grid Origin Radial AddPoint)
variable {X : Type} {Q : X → X → Prop} {e f : X}

structure LeanPencils (Q : X → X → Prop) (e f : X) : Prop where
  cover : ∀ x, ∃ a b, Grid Q e f a b x
  strip : ∀ a o x, Origin Q o → Grid Q e f a o x → x=a
  reverse : ∀ x a, Radial Q e a → Q x a → Q a x
  swap : ∀ a b c d x y u v, Grid Q e f a b x → Grid Q e f c d y →
    Grid Q e f b a u → Grid Q e f d c v →
    (Origin Q b ∨ Origin Q c ∨ Origin Q d) → Q x y → Q u v
  lines : ∀ y x z w u v a, (Radial Q e x ∨ Radial Q e z) → Q x y → Q z y →
    AddPoint Q e f x w z → Scale Q e f a w u → AddPoint Q e f x u v → Q v y

end

/-! ## NativeReplaySeparation -/
section
open NativeIncidencePlane (Grid Origin Same)
variable {X : Type} {Q : X → X → Prop} {e f x y z o : X}

theorem LeanPencils.strip_eq (p : LeanPencils Q e f)
    (hs : Same Q e y x) (hy : NativeIncidencePlane.Radial Q e y)
    (ho : Origin Q o) (hg : Grid Q e f x o z) : x=y := by
  have ht : Grid Q e f y o z :=
    ⟨hy,hg.2.1,fun w hw => (hs w hw).trans (hg.2.2.1 w hw),hg.2.2.2⟩
  exact (p.strip _ _ _ ho hg).symm.trans (p.strip _ _ _ ho ht)

end

end Concise.NativeIncidenceDiagram

/-! ## NativeStepTransfer -/
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (Origin Radial Grid Same Corner Plus)
variable {X : Type} {Q : X → X → Prop} {e f a b c d o u v : X}

/-- The diagonal pencil does not distinguish the two grid points. -/
def Across (Q : X → X → Prop) (e f a b c d : X) :=
  ∃ x y k, Grid Q e f a b x ∧ Grid Q e f c d y ∧ Corner Q e f k ∧ Same Q k x y

def RayPair (Q : X → X → Prop) (e f a b c d : X) :=
  ∃ x y, Grid Q e f a b x ∧ Grid Q e f c d y ∧ Radial Q x y

/-- Every diagonal parallel cuts every column exactly once in height.
Transposing either grid point leaves the diagonal comparison invariant. -/
structure Transversal (Q : X → X → Prop) (e f : X) : Prop where
  cross : ∀ a b c, Radial Q e a → Radial Q e b → Radial Q e c →
    ∃ d, ∀ t, Across Q e f a b c t ↔ t=d
  flip : ∀ a b c d, Across Q e f a b c d → Across Q e f a b d c

/-- A vertical motion, common to all columns, raises the zero row to
the marked row and carries diagonal parallels into diagonal parallels.
No inverse, uniqueness or iteration law is imposed. -/
def Rise (Q : X → X → Prop) (e f : X) :=
  ∃ U : X → X → Prop, (∀ o, Origin Q o → U o e) ∧
    (∀ a, Radial Q e a → ∃ b, U a b) ∧
    ∀ a b c d u v, Across Q e f a b c d → U b u → U d v → Across Q e f a u c v

/-- Project onto the vertical axis along a diagonal parallel, keep
the old column and take the projected height. Test this motion only
on rays meeting the marked column. -/
def Shear (Q : X → X → Prop) (e f : X) :=
  ∀ o b c d u v, Origin Q o → Across Q e f e b o u → Across Q e f c d o v →
    RayPair Q e f e b c d → RayPair Q e f e u c v

structure PencilMoves (Q : X → X → Prop) (e f : X) : Prop where
  grid : LeanPencils Q e f
  diagonal : Transversal Q e f
  rise : Rise Q e f
  shear : Shear Q e f

theorem Across.reverse (h : Across Q e f a b c d) : Across Q e f c d a b := by
  obtain ⟨x,y,k,hx,hy,hk,hs⟩ := h
  exact ⟨y,x,k,hy,hx,hk,fun w hw => (hs w hw).symm⟩

theorem Across.axes (h : Across Q e f a b c d) :
    Radial Q e a ∧ Radial Q e b ∧ Radial Q e c ∧ Radial Q e d := by
  obtain ⟨_,_,_,hx,hy,_⟩ := h
  exact ⟨hx.1,hx.2.1,hy.1,hy.2.1⟩

namespace PencilMoves
variable (p : PencilMoves Q e f)
include p

theorem make (a b : X) (ha : Radial Q e a) (hb : Radial Q e b) :
    ∃ x, Grid Q e f a b x := by
  obtain ⟨d,h⟩ := p.diagonal.cross a b a ha hb ha
  obtain ⟨x,_,_,hx,_⟩ := (h d).mpr rfl
  exact ⟨x,hx⟩

theorem on_axis (ha : Radial Q e a) (ho : Origin Q o) : Grid Q e f a o a := by
  obtain ⟨x,hx⟩ := p.make _ _ ha (zero_axis ho)
  exact (p.grid.strip _ _ _ ho hx) ▸ hx

theorem zero_unique (hu : Origin Q u) (hv : Origin Q v) : u=v :=
  p.grid.strip_eq (fun w _ => ⟨fun h => False.elim (hv w h),fun h => False.elim (hu w h)⟩)
    (zero_axis hv) hu (p.on_axis (zero_axis hu) hu)

theorem last (h : Across Q e f a b c u) (g : Across Q e f a b c v) : u=v := by
  obtain ⟨d,hd⟩ := p.diagonal.cross a b c h.axes.1 h.axes.2.1 h.axes.2.2.1
  exact ((hd _).mp h).trans ((hd _).mp g).symm

theorem horizontal (ho : Origin Q o) :
    Across Q e f a b c o ↔ Plus Q e f a b c := by
  constructor
  · rintro ⟨x,y,k,hx,hy,hk,hs⟩
    exact ⟨hy.1,x,k,hx,hk,(p.grid.strip _ _ _ ho hy) ▸ hs⟩
  · rintro ⟨hc,x,k,hx,hk,hs⟩
    exact ⟨x,c,k,hx,p.on_axis hc ho,hk,hs⟩

theorem vertical (ho : Origin Q o) :
    Across Q e f a b o c ↔ Plus Q e f a b c :=
  (Iff.intro (p.diagonal.flip a b o c) (p.diagonal.flip a b c o)).trans (p.horizontal ho)

theorem commute (ho : Origin Q o) (h : Plus Q e f a b c) : Plus Q e f b a c :=
  (p.vertical ho).mp (Across.reverse (p.diagonal.flip _ _ _ _ ((p.vertical ho).mpr h).reverse))

theorem sum_exists (ho : Origin Q o) (ha : Radial Q e a) (hb : Radial Q e b) :
    ∃ c, Plus Q e f a b c := by
  obtain ⟨c,hc⟩ := p.diagonal.cross a b o ha hb (zero_axis ho)
  exact ⟨c,(p.vertical ho).mp ((hc c).mpr rfl)⟩

theorem plus_zero (ha : Radial Q e a) (ho : Origin Q o) : Plus Q e f a o a := by
  obtain ⟨_,_,_,k,_,hk,_⟩ := p.sum_exists ho ha (zero_axis ho)
  exact ⟨ha,a,k,p.on_axis ha ho,hk,fun _ _ => Iff.rfl⟩

theorem single (ho : Origin Q o) (h : Plus Q e f a b u) (g : Plus Q e f a b v) : u=v :=
  p.last ((p.vertical ho).mpr h) ((p.vertical ho).mpr g)

theorem cancel (ho : Origin Q o) (h : Plus Q e f a u c) (g : Plus Q e f a v c) : u=v :=
  p.last ((p.vertical ho).mpr h).reverse ((p.vertical ho).mpr g).reverse

theorem solve (ho : Origin Q o) (ha : Radial Q e a) (hc : Radial Q e c) :
    ∃ b, Plus Q e f a b c := by
  obtain ⟨b,hb⟩ := p.diagonal.cross o c a (zero_axis ho) hc ha
  exact ⟨b,(p.vertical ho).mp ((hb b).mpr rfl).reverse⟩

end PencilMoves

end Concise.NativeIncidenceDiagram

/-! ## NativePencilOrbitData -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open Seed Direction Generation
variable {X : Type}
variable {x r t u l : X}
variable {K : X → X → X → Prop} {S : X → X → Prop}

def Transport (K : X → X → X → Prop) (S : X → X → Prop) :=
  (∀ x, ∃ u, S x u) ∧ (∀ u, ∃ x, S x u) ∧ KeepsLabels K S

theorem Transport.bridge (t : Transport K S) : Bridge (KernelEdges K) (KernelEdges K) S :=
  ⟨t.1,t.2.1,fun l r => KeepsLabels.edges t.2.2 l r⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation

/-! ## NativeCompleteOrbit -/
section
variable {X : Type}
variable {e x : X}
variable {K : X → X → X → Prop}
variable {D : X → X → Prop}

def LabelOrbit (K : X → X → X → Prop) (e x : X) :=
  ∃ D, Transport K D ∧ D e x

end

/-! ## NativeSightResponse -/
section
variable {X : Type}
variable {k d : X}
variable {K : X → X → X → Prop}
variable {D : X → X → Prop} {h : X}

theorem Transport.links (d : Transport K D) : Bridge (Links K) (Links K) D :=
  ⟨d.1,d.2.1,fun h k => or_congr (d.bridge.edge h k) (d.bridge.edge k h)⟩

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

/-! ## NativePolarArithmetic -/
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (Radial)
variable {X : Type} {Q : X → X → Prop}

/-- There is a radial output and it is unique among all points. -/
def AxisValue (Q : X → X → Prop) (e : X) (P : X → Prop) :=
  ∃ z, Radial Q e z ∧ P z ∧ ∀ w, P w → w=z

end Concise.NativeIncidenceDiagram

/-! ## NativePolarReturnLaw -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation
variable {X : Type} {Q : X → X → Prop}

theorem unchanged (Q : X → X → Prop) : Generation.Parallel Q Eq := by
  refine ⟨fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩,?_⟩
  rintro _ _ _ _ _ _ rfl rfl
  exact Iff.rfl

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

/-! ## NativePolarTransportBase -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Seed Direction Generation
open NativeIncidencePlane (Radial Grid)
open NativeIncidencePlane (Same)
variable {X : Type} {Q : X → X → Prop}
variable {e f k x z : X}

def Adjoint (Q : X → X → Prop) (e f x z : X) :=
  Radial Q e z ∧ ∃ k, Grid Q e f e x k ∧ Same Q k z f

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar

/-! ## NativeProfileBridge -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
variable {X Y : Type} {Q : X → X → Prop} {R : Y → Y → Prop}
variable {x y : X} {p q : Y}
variable {G : X → Y → Prop}

theorem Bridge.same_row (d : Bridge Q R G) (gp : G x p) (gq : G x q) : SameRow R p q := by
  intro r
  obtain ⟨y,gy⟩ := d.right r
  exact (d.edge gp gy).symm.trans (d.edge gq gy)

end Concise.NativeIncidenceDiagram.LocalBook.Profile

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation

/-! ## ReturnExcBound -/
section
open NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h i k x y z u v t : X}
variable {D : X → X → Prop}

theorem ex_bridge (sym : ∀ x y, Q x y → Q y x) (d : Bridge Q Q D) :
    ∃ T, Bridge Q Q T ∧ ∀ x y z, D x y → SameRow Q y z → T x z := by
  let T := fun x z => ∃ y, D x y ∧ SameRow Q y z
  have stay {x y} (h : D x y) : T x y := ⟨y,h,fun _ => Iff.rfl⟩
  refine ⟨T,⟨fun x => (d.left x).imp fun _ => stay,fun x => (d.right x).imp fun _ => stay,?_⟩,
    fun _ y _ v a => ⟨y,v,a⟩⟩
  rintro x y u v ⟨a,xa,au⟩ ⟨b,yb,bv⟩
  exact (d.edge xa yb).trans ((au b).trans
    ⟨fun h => sym _ _ ((bv u).mp (sym _ _ h)),fun h => sym _ _ ((bv u).mpr (sym _ _ h))⟩)

/-- In a stationary frame, every direction turns to one of the two
    marks. Find a quiet image of the reference using the last layer. -/
theorem ex_quiet_image (spin : ∀ x, ∃ D y, Bridge Q Q D ∧ D x y ∧ (y=e ∨ y=o))
    (axis : ∀ x, Radial Q e x → x=e ∨ x=o)
    (miss : ¬ ∃ z, Q e z ∧ Q o z) (ret : sx_return Q e) :
    ∃ D f, Bridge Q Q D ∧ D e f ∧ sx_quiet Q e f := by
  obtain ⟨S,r,se,_⟩ := ret
  obtain ⟨y,q⟩ := r (fun A => A e → ∃ y, sx_quiet Q y e)
    (fun h => ⟨e,h⟩) (fun _ _ ⟨y,_,_,h⟩ => ⟨y,h⟩) se
  obtain ⟨D,b,d,yb,p⟩ := spin y
  obtain ⟨f,ef⟩ := d.left e
  have bf := rr_quiet d yb ef q
  refine ⟨D,f,d,ef,?_⟩
  rcases p with eq|eq
  · exact eq ▸ bf
  subst b
  intro t rt
  rcases axis t rt with eq|eq
  · subst t
    exact bf e (.inr fun ⟨k,ok,ek⟩ => miss ⟨k,ek,ok⟩)
  subst t
  exact bf o (.inl rfl)

/-- Follow an image of the reference through the layers. Its whole
    quiet class lands at the two marks in the returning layer. -/
theorem ex_quiet_bound (sym : ∀ x y, Q x y → Q y x) (ne : ¬ Origin Q e) (axis : ∀ x, Radial Q e x → x=e ∨ x=o)
    (ret : sx_return Q e) (d : Bridge Q Q D) (ef : D e f) (q : sx_quiet Q e f) :
    ∃ T, Bridge Q Q T ∧ ∀ x, sx_quiet Q e x → ∃ y, T x y ∧ (y=e ∨ y=o) := by
  obtain ⟨S,r,_,endp⟩ := ret
  have out := r (fun A => (∃ G x, Bridge Q Q G ∧ G e x ∧ A x) ∧
    ∃ T, Bridge Q Q T ∧ ∀ x y, sx_quiet Q e x → T x y → A y)
    ⟨⟨_,_,d,ef,q⟩,Eq,⟨fun x => ⟨x,rfl⟩,fun x => ⟨x,rfl⟩,by
      rintro _ _ _ _ rfl rfl
      exact Iff.rfl⟩,fun _ _ h a => a ▸ h⟩ (by
    rintro A ⟨⟨G,x,g,ex,ax⟩,_⟩
    obtain ⟨u,fu⟩ := g.left f
    have nx : ¬ Origin Q x := fun v => ne ((g.origin ex).mpr v)
    exact ⟨⟨_,u,rr_compose d g,⟨f,ef,fu⟩,x,nx,ax,rr_quiet g ex fu q⟩,
      G,g,fun _ _ z v => ⟨x,nx,ax,rr_quiet g ex v z⟩⟩)
  obtain ⟨T,t,b⟩ := out.2
  obtain ⟨U,u,g⟩ := ex_bridge sym t
  refine ⟨U,u,?_⟩
  intro x a
  obtain ⟨y,v⟩ := t.left x
  obtain ⟨z,rz,row⟩ := endp _ (b _ _ a v)
  exact ⟨z,g x y z v (fun i => (row i).symm),axis _ rz⟩

theorem ex_three (d : Bridge Q Q D) (xa : D x a) (yb : D y b) (zc : D z c)
    (aa : a=e ∨ a=o) (bb : b=e ∨ b=o) (cc : c=e ∨ c=o) :
    SameRow Q x y ∨ SameRow Q x z ∨ SameRow Q y z := by
  rcases aa with rfl|rfl <;> rcases bb with rfl|rfl <;> rcases cc with rfl|rfl
  all_goals first
    | exact .inl (d.flip.same_row xa yb)
    | exact .inr (.inl (d.flip.same_row xa zc))
    | exact .inr (.inr (d.flip.same_row yb zc))

end

/-! ## ReturnExcNeighbors -/
section
open NativeIncidencePlane (Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h l m x y z w u v : X}
open NativeIncidencePlane (Same)
variable {D : X → X → Prop}
variable {M : X → X → Prop}

/-- Every three entries contain two with identical incidence rows. -/
def ex_few (Q : X → X → Prop) (A : X → Prop) :=
  ∀ x y z, A x → A y → A z → SameRow Q x y ∨ SameRow Q x z ∨ SameRow Q y z

theorem ex_pull (sym : ∀ x y, Q x y → Q y x) (m : Generation.Parallel Q M)
    {A B : X → Prop} (few : ex_few Q B) (go : ∀ x y, M x y → A x → B y) :
    ex_few Q A := by
  intro a b c ha hb hc
  obtain ⟨u,au⟩ := m.total a
  obtain ⟨v,bv⟩ := m.total b
  obtain ⟨w,cw⟩ := m.total c
  have r : Generation.Parallel Q (fun x y => M y x) :=
    ⟨m.onto,m.total,fun n l s => (m.compare n l s).symm⟩
  rcases few u v w (go _ _ au ha) (go _ _ bv hb) (go _ _ cw hc) with eq|eq|eq
  · exact .inl (dc_parallel_row sym r au bv eq)
  · exact .inr (.inl (dc_parallel_row sym r au cw eq))
  exact .inr (.inr (dc_parallel_row sym r bv cw eq))

/-- The two row bound passes to e by one inverse shift. If o has a
    loop, it passes to o by a second inverse shift. -/
theorem ex_neighbors (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (axis : ∀ x, Radial Q e x → x=e ∨ x=o) (ret : sx_return Q e)
    (d : Bridge Q Q D) (ef : D e f) (q : sx_quiet Q e f) (ee : Q e e)
    (miss : ¬ ∃ z, Q e z ∧ Q o z) :
    ex_few Q (Q e) ∧ (Q o o → ex_few Q (Q o)) := by
  have ne := ex_live_e sym step
  obtain ⟨_,g,bound⟩ := ex_quiet_bound sym ne axis ret d ef q
  have off : ex_few Q (sx_quiet Q e) := by
    intro x y z a b c
    obtain ⟨u,xu,p⟩ := bound x a
    obtain ⟨v,yv,r⟩ := bound y b
    obtain ⟨w,zw,s⟩ := bound z c
    exact ex_three g xu yv zw p r s
  have few : ex_few Q (Q e) := ex_pull sym step.1 off fun x y xy ex =>
    ((ex_contact sym step ret).2 x y xy).mp (sym _ _ ex)
  refine ⟨few,fun oo => ex_pull sym step.1 few ?_⟩
  intro x y xy ox
  have same : Same Q e o x := by
    intro a ra
    rcases axis a ra with eq|eq
    · subst a
      exact ⟨fun h => (miss ⟨o,sym _ _ h,oo⟩).elim,
        fun h => (miss ⟨x,sym _ _ h,ox⟩).elim⟩
    subst a
    exact ⟨fun _ => sym _ _ ox,fun _ => oo⟩
  exact sym _ _ (((step.1.compare ne step.2.1 xy).mp same e (.inl rfl)).mp ee)

end

/-! ## ReturnExcStationary -/
section
open NativeIncidencePlane (Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h i l x y z w u t : X}
variable {D : X → X → Prop}
variable {M : X → X → Prop}

/-- A common neighbor of the reference and its quiet image cannot
    turn to either of the two marks. -/
theorem ex_excess (sym : ∀ x y, Q x y → Q y x)
    (spin : ∀ x, ∃ D y, Bridge Q Q D ∧ D x y ∧ (y=e ∨ y=o))
    (axis : ∀ x, Radial Q e x → x=e ∨ x=o)
    (miss : ¬ ∃ z, Q e z ∧ Q o z) (ee : Q e e) (ff : Q f f) (q : sx_quiet Q e f)
    (few : ex_few Q (Q e)) (second : Q o o → ex_few Q (Q o)) : False := by
  have no : ¬ Q f e := q e (.inl rfl)
  have apart : ¬ Radial Q e f := by
    intro h
    rcases axis _ h with eq|eq
    · exact no (eq.symm ▸ ee)
    exact q o (.inr miss) (eq ▸ ff)
  apply apart
  right
  rintro ⟨t,et,ft⟩
  obtain ⟨D,y,d,ty,p⟩ := spin t
  have nt : ¬ Q t t := by
    intro tt
    have small : ex_few Q (Q y) := by
      rcases p with eq|eq
      · exact eq.symm ▸ few
      subst y
      exact second ((d.edge ty ty).mp tt)
    obtain ⟨b,eb⟩ := d.left e
    obtain ⟨c,fc⟩ := d.left f
    rcases small b c y ((d.edge ty eb).mp (sym _ _ et))
      ((d.edge ty fc).mp (sym _ _ ft)) ((d.edge ty ty).mp tt) with r|r|r
    · exact no ((rr_row_copy d.flip eb fc r e).mp ee)
    · exact no (sym _ _ ((rr_row_copy d.flip eb ty r f).mpr (sym _ _ ft)))
    exact no ((rr_row_copy d.flip fc ty r e).mpr (sym _ _ et))
  have yo := p.resolve_left fun eq => nt ((d.edge ty ty).mpr (eq.symm ▸ ee))
  subst y
  obtain ⟨u,ue⟩ := d.right e
  have uu := (d.edge ue ue).mpr ee
  have dis : ¬ ∃ z, Q u z ∧ Q t z := by
    rintro ⟨z,uz,tz⟩
    obtain ⟨w,zw⟩ := d.left z
    exact miss ⟨w,(d.edge ue zw).mp uz,(d.edge ty zw).mp tz⟩
  have ru : Radial Q e u := by
    right
    rintro ⟨z,ez,uz⟩
    rcases few e t z ee et ez with r|r|r
    · exact no (sym _ _ ((r f).mpr (sym _ _ ft)))
    · exact dis ⟨e,sym _ _ ((r u).mpr (sym _ _ uz)),sym _ _ et⟩
    exact dis ⟨u,uu,(r u).mpr (sym _ _ uz)⟩
  rcases axis u ru with eq|eq
  · subst u
    exact dis ⟨e,ee,sym _ _ et⟩
  exact nt ((d.edge ty ty).mpr (eq ▸ uu))

theorem ex_not_still (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (ret : sx_return Q e)
    (loc : ∀ a, Radial Q e a → a=o ∨ ∃ P R, sc_pair Q P R ∧ P e a) (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y) : ¬ rb_still Q e := by
  intro fixed
  obtain ⟨_,miss,_⟩ := ex_exception sym step ret loc turn
  have ne := ex_live_e sym step
  have axis : ∀ x, Radial Q e x → x=e ∨ x=o := by
    intro x r
    rcases loc _ r with eq|⟨_,_,p,ex⟩
    · exact .inr eq
    have same := fixed _ _ p _ ex
    exact .inl (r.resolve_right fun h => ne fun t et => h ⟨t,et,(same _).mp et⟩).symm
  have no : ¬ Q o e := fun oe =>
    ((ex_contact sym step ret).2 o e step.2.1).mp oe o (.inr miss) (sym _ _ oe)
  obtain ⟨t,r,et⟩ := (step.2.2 _ _ step.2.1).resolve_left no
  have te := (axis _ r).resolve_right fun h => no (h ▸ sym _ _ et)
  have ee : Q e e := te ▸ et
  have spin : ∀ x, ∃ D y, Bridge Q Q D ∧ D x y ∧ (y=e ∨ y=o) := by
    intro x
    obtain ⟨y,D,d,xy,a⟩ := turn x
    obtain ⟨z,r,row⟩ := a
    obtain ⟨T,g,l⟩ := ex_bridge sym d
    exact ⟨T,z,g,l x y z xy (fun i => (row i).symm),axis _ r⟩
  obtain ⟨D,f,d,ef,q⟩ := ex_quiet_image spin axis miss ret
  obtain ⟨few,second⟩ := ex_neighbors sym step axis ret d ef q ee miss
  exact ex_excess sym spin axis miss ee ((d.edge ef ef).mp ee) q few second

end

/-! ## ReturnExcIsolation -/
section
open NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e o a b c d h x y z t : X}
variable {D : X → X → Prop}
variable {M : X → X → Prop}

/-- Isolation is a theorem about bare incidence and a parallel motion.
    In particular, no calibration, common transverse comparison,
    separation of names or product law appears among the hypotheses. -/
theorem ex_origin (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (ret : sx_return Q e) (loc : ∀ a, Radial Q e a → a=o ∨ ∃ P R, sc_pair Q P R ∧ P e a)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y) : Origin Q o :=
  ex_moving sym step ret loc (ex_exception sym step ret loc turn).2.2.2
    (ex_not_still sym step ret loc turn)

/-- The omitted target is precisely the unique silent point. Every
    other point has an actual contact, constructively. -/
theorem ex_classify (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (ret : sx_return Q e) (loc : ∀ a, Radial Q e a → a=o ∨ ∃ P R, sc_pair Q P R ∧ P e a)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y) :
    ∀ x, (Origin Q x ↔ x=o) ∧ (x=o ∨ ∃ t, Q x t) := by
  have zero := ex_origin sym step ret loc turn
  have ne := ex_live_e sym step
  have pin {x : X} (h : Origin Q x) : x=o := by
    rcases loc x (.inr fun ⟨z,_,xz⟩ => h z xz) with eq|⟨_,_,p,ex⟩
    · exact eq
    exact (ne ((sc_origin p ex).mpr h)).elim
  intro x
  refine ⟨⟨pin,fun eq => eq.symm ▸ zero⟩,?_⟩
  obtain ⟨y,D,d,xy,a,r,row⟩ := turn x
  rcases loc a r with eq|⟨_,_,p,ea⟩
  · subst a
    exact .inl (pin ((d.origin xy).mpr (fun t yt => zero t ((row t).mpr yt))))
  obtain ⟨b,be⟩ := (ex_contact sym step ret).1
  obtain ⟨c,bc⟩ := p.2.1.1 b
  obtain ⟨t,tc⟩ := d.right c
  exact .inr ⟨t,(d.edge xy tc).mpr ((row c).mp ((p.2.2 ea bc).mp (sym _ _ be)))⟩

end

/-! ## IntrinsicRowsAcross -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {a b c d h k m x y z w u v t : X}
variable {Y : Type} {R : Y → Y → Prop} {D : X → Y → Prop}
variable {M N : X → X → Prop}
variable {a b c d : Y}

theorem ir_parallel (g : Bridge Q R D) (m : Generation.Parallel Q M) :
    Generation.Parallel R (ir_push D M) := by
  refine ⟨ir_total g m.total,ir_onto g m.onto,?_⟩
  rintro t a b c d nt ⟨x,u,xa,uc,p⟩ ⟨y,v,yb,vd,q⟩
  obtain ⟨k,kt⟩ := g.right t
  have nk : ¬ Origin Q k := fun z => nt ((g.origin kt).mp z)
  exact (ir_same g kt xa yb).symm.trans ((m.compare nk p q).trans (ir_same g kt uc vd))

/-- If the second input has aliases, a pushed probe may start at any of
    them. The second motion of the pair and symmetry of the graph make
    the answer independent of that choice. -/
theorem ir_hit (g : Bridge Q R D) (sy : ∀ x y, Q x y → Q y x)
    (m : sc_pair Q M N) (xa : D x a) (yb : D y b) :
    ProbeHit Q M x y ↔ ProbeHit R (ir_push D M) a b := by
  constructor
  · rintro ⟨z,yz,h⟩
    obtain ⟨c,zc⟩ := g.left z
    exact ⟨c,⟨y,z,yb,zc,yz⟩,(g.edge xa zc).mp h⟩
  rintro ⟨c,⟨u,v,ub,vc,uv⟩,h⟩
  obtain ⟨w,yw⟩ := m.1.1 y
  obtain ⟨z,zx⟩ := m.2.1.2.1 x
  have uz := (m.2.2 uv zx).mpr (sy _ _ ((g.edge xa vc).mpr h))
  have yz := (g.flip.same_row ub yb z).mp uz
  exact ⟨w,yw,sy _ _ ((m.2.2 yw zx).mp yz)⟩

theorem ir_turn (g : Bridge Q R D) (sy : ∀ x y, Q x y → Q y x) (t : sc_turn Q M) :
    sc_turn R (ir_push D M) := by
  refine ⟨ir_total g t.1,ir_onto g t.2.1,?_⟩
  rintro a b c d ⟨x,u,xa,uc,p⟩ ⟨y,v,yb,vd,q⟩ U V m
  have s := ir_push_sym g sy
  exact (ir_hit g.flip s m xa yb).trans
    ((t.2.2 p q _ _ (ir_pair g.flip m)).trans (ir_hit g.flip s m uc vd).symm)

end

/-! ## ReturnMeetMove -/
section
open NativeIncidencePlane (Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e o a b c d h i j k x y z w u v t : X}
open NativeIncidencePlane (Same)
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {H J P T : X → X → Prop}
variable {Y : Type} {R : Y → Y → Prop}

/-- A stationary row anywhere forces the reference row to be stationary
when the turns and paired motions cover each direction. -/
theorem mt_mv_still (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (fixed : rb_still Q y) : rb_still Q e := by
  obtain ⟨a,D,d,ya,ea⟩ := turn y
  have fixedA : rb_still Q a := by
    intro H J p z az
    obtain ⟨w,wz⟩ := d.right z
    exact (ir_push_row d ya wz).mp
      (fixed _ _ (ir_pair d.flip p) w ⟨a,z,ya,wz,az⟩)
  obtain ⟨_,_,p,u⟩ := ex_cover_axis axes ea
  intro H J h z ez t
  exact (fixedA _ _ (rb_shift_back p) _ u t).symm.trans
    (fixedA _ _ (sc_join (rb_shift_back p) h) _ ⟨e,u,ez⟩ t)

/-- A turn transports the reference contact alternative to any line. -/
theorem mt_mv_decide (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (self : sx_quiet Q e e) (k x : X) :
    (∃ a, Radial Q k a ∧ Q x a) ∨ sx_quiet Q k x := by
  obtain ⟨c,D,d,kc,ec⟩ := turn k
  obtain ⟨u,xu⟩ := d.left x
  rcases mt_decide sym step self u with ⟨t,rt,ut⟩|q
  · obtain ⟨b,bt⟩ := d.right t
    have ct := ex_transitive sym axes turn (total_aligned_flip ec)
      (show Aligned Q e t from ⟨_,rt,fun _ => Iff.rfl⟩)
    obtain ⟨a,ra,row⟩ := (ir_aligned d kc bt).mpr ct
    exact .inl ⟨a,ra,sym _ _ ((row x).mpr (sym _ _ ((d.edge xu bt).mpr ut)))⟩
  exact .inr (rr_quiet d.flip kc xu
    (ex_reverse sym axes turn (ex_along sym axes turn ec (ex_reverse sym axes turn q))))

/-- The isolated contact stays unique up to rows after moving the column
along its line. -/
theorem mt_mv_pin (sym : ∀ x y, Q x y → Q y x)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (pin : ∀ z, sx_quiet Q e z → Q z k → z=e)
    (kb : Aligned Q k b) (qx : sx_quiet Q e x) (qz : sx_quiet Q e z)
    (xb : Q x b) (zb : Q z b) : SameRow Q x z := by
  obtain ⟨_,_,p,bk⟩ := ex_orbit sym axes turn (total_aligned_flip kb)
  obtain ⟨u,xu⟩ := p.2.1.1 x
  obtain ⟨v,zv⟩ := p.2.1.1 z
  have ue := pin u (ex_along sym axes turn (p.2.1.aligned xu) qx)
    (sym _ _ ((p.2.2 bk xu).mp (sym _ _ xb)))
  have ve := pin v (ex_along sym axes turn (p.2.1.aligned zv) qz)
    (sym _ _ ((p.2.2 bk zv).mp (sym _ _ zb)))
  apply (ge_rows (sc_swap sym p) xu zv).mpr
  subst u
  subst v
  exact fun _ => Iff.rfl

/-- A common column on a line gives the same reading on the whole line. -/
theorem mt_mv_common (sym : ∀ x y, Q x y → Q y x)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (kb : Aligned Q k b) (xb : Q x b) (zb : Q z b) : Same Q k x z := by
  intro t rt
  obtain ⟨a,ra,row⟩ := ex_transitive sym axes turn (total_aligned_flip kb)
    (show Aligned Q k t from ⟨_,rt,fun _ => Iff.rfl⟩)
  have equiv (w : X) : Q w a ↔ Q w t :=
    ⟨fun h => sym _ _ ((row w).mp (sym _ _ h)),fun h => sym _ _ ((row w).mpr (sym _ _ h))⟩
  exact (equiv x).symm.trans ((rb_shift_meet sym xb zb a ra).trans (equiv z))

/-- Moving both positive readings first by a paired motion and then
by the displacement reduces their joint uniqueness to the given pin. -/
theorem mt_mv_cross (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (self : sx_quiet Q e e)
    (pin : ∀ z, sx_quiet Q e z → Q z k → z=e)
    (ky : M k y) (still : sx_quiet Q k y)
    (ea : Aligned Q e a) (kb : Aligned Q k b)
    (xa : Q x a) (za : Q z a) (xb : Q x b) (zb : Q z b) : SameRow Q x z := by
  obtain ⟨_,_,p,ae⟩ := ex_orbit sym axes turn (total_aligned_flip ea)
  obtain ⟨c,bc⟩ := p.1.1 b
  obtain ⟨u,xu⟩ := p.2.1.1 x
  obtain ⟨v,zv⟩ := p.2.1.1 z
  have ue := sym _ _ ((p.2.2 ae xu).mp (sym _ _ xa))
  have ve := sym _ _ ((p.2.2 ae zv).mp (sym _ _ za))
  have uc := sym _ _ ((p.2.2 bc xu).mp (sym _ _ xb))
  have vc := sym _ _ ((p.2.2 bc zv).mp (sym _ _ zb))
  have kc := (p.1.2.2 bc k).mp kb
  have nk := ex_live (ex_live_e sym step) axes turn k
  obtain ⟨w,uw⟩ := step.1.total u
  obtain ⟨j,vj⟩ := step.1.total v
  have same := (step.1.compare nk uw vj).mp (mt_mv_common sym turn axes kc uc vc)
  have off := (ex_contact_of sym step self).2
  rcases mt_mv_decide sym step turn axes self k w with ⟨r,rr,wr⟩|q
  · have row := mt_mv_pin sym turn axes pin ⟨r,rr,fun _ => Iff.rfl⟩
      ((off _ _ uw).mp ue) ((off _ _ vj).mp ve) wr ((same r rr).mp wr)
    exact (ge_rows (sc_swap sym p) xu zv).mpr
      (dc_parallel_row sym (parallel_reverse step.1) uw vj row)
  have sk : Same Q k w y := fun t rt =>
    ⟨fun h => (q _ rt h).elim,fun h => (still _ rt h).elim⟩
  obtain ⟨r,rr,row⟩ := kc
  have ur := sym _ _ ((row u).mpr (sym _ _ uc))
  exact (ex_self sym axes turn self k _ rr (((step.1.compare nk uw ky).mpr sk r rr).mp ur)).elim

/-- Conjugate the displacement by a turn taking k to the reference
line. This brings two points quiet on both lines back to points with
a shared positive reading on the k-line. -/
theorem mt_mv_joint (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (self : sx_quiet Q e e)
    (pin : ∀ z, sx_quiet Q e z → Q z k → z=e)
    (ky : M k y) (still : sx_quiet Q k y)
    (qx : sx_quiet Q e x) (qz : sx_quiet Q e z)
    (kx : sx_quiet Q k x) (kz : sx_quiet Q k z) : SameRow Q x z := by
  obtain ⟨a,D,d,ka,ea⟩ := turn k
  obtain ⟨b,be⟩ := d.right e
  have kb := (ir_aligned d ka be).mpr (total_aligned_flip ea)
  let T := ir_push (fun u v => D v u) M
  have g : Generation.Parallel Q T := ir_parallel d.flip step.1
  have positive : ∀ i w, T i w → sx_quiet Q k w → Q i b := by
    rintro i w ⟨u,v,iu,wv,uv⟩ kw
    have av := rr_quiet d ka wv kw
    have ev := ex_reverse sym axes turn
      (ex_along sym axes turn (total_aligned_flip ea) (ex_reverse sym axes turn av))
    exact (d.edge iu be).mpr (((ex_contact_of sym step self).2 _ _ uv).mpr ev)
  obtain ⟨i,ix⟩ := g.onto x
  obtain ⟨j,jz⟩ := g.onto z
  have ib := positive i x ix kx
  have jb := positive j z jz kz
  have same := (g.compare (ex_live_e sym step) ix jz).mpr
    (fun t rt => ⟨fun h => (qx _ rt h).elim,fun h => (qz _ rt h).elim⟩)
  apply dc_parallel_row sym g ix jz
  rcases mt_decide sym step self i with ⟨r,rr,ir⟩|qi
  · exact mt_mv_cross sym step turn axes self pin ky still
      ⟨r,rr,fun _ => Iff.rfl⟩ kb ir ((same r rr).mp ir) ib jb
  exact mt_mv_pin sym turn axes pin kb qi
    (fun t rt jt => qi t rt ((same t rt).mpr jt)) ib jb

/-- If the displacement preserves silence on k's line, its image of k
is quiet on both lines. Every paired motion fixes that row, and a turn
carries this conclusion back to the reference. -/
theorem mt_preserved (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (self : sx_quiet Q e e) (ek : Q e k)
    (pin : ∀ z, sx_quiet Q e z → Q z k → z=e)
    (ky : M k y) (still : sx_quiet Q k y) : rb_still Q e := by
  have ey := ((ex_contact_of sym step self).2 _ _ ky).mp (sym _ _ ek)
  apply mt_mv_still axes turn (y:=y)
  intro H J p z yz
  have a := p.1.aligned yz
  exact mt_mv_joint sym step turn axes self pin ky still ey
    (ex_along sym axes turn a ey) still (ex_along sym axes turn a still)

end

/-! ## ReturnMeetMoveFew -/
section
open NativeIncidencePlane (Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e o a b c d h k x y z w u v t : X}
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {P T : X → X → Prop}
variable {Y : Type} {R : Y → Y → Prop}

/-- Transport a two-row bound along a whole incidence motion. -/
theorem mt_mv_few (d : Bridge Q Q D) (xy : D x y) (few : ex_few Q (Q y)) :
    ex_few Q (Q x) := by
  intro a b c xa xb xc
  obtain ⟨u,au⟩ := d.left a
  obtain ⟨v,bv⟩ := d.left b
  obtain ⟨w,cw⟩ := d.left c
  rcases few u v w ((d.edge xy au).mp xa) ((d.edge xy bv).mp xb)
    ((d.edge xy cw).mp xc) with r|r|r
  · exact .inl ((ir_push_row d au bv).mpr r)
  · exact .inr (.inl ((ir_push_row d au cw).mpr r))
  exact .inr (.inr ((ir_push_row d bv cw).mpr r))

/-- Under stationarity each direction has a single row, so turns
may land at the literal reference. -/
theorem mt_mv_spin (sym : ∀ x y, Q x y → Q y x)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (fixed : rb_still Q e) (x : X) : ∃ D, Bridge Q Q D ∧ D x e := by
  obtain ⟨a,D,d,xa,ea⟩ := turn x
  obtain ⟨_,_,p,u⟩ := ex_cover_axis axes ea
  obtain ⟨T,g,v⟩ := ex_bridge sym d
  exact ⟨T,g,v x a e xa (fun t => (fixed _ _ p _ u t).symm)⟩

/-- The column k can meet only e and a single other row. -/
theorem mt_mv_small (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (self : sx_quiet Q e e)
    (pin : ∀ z, sx_quiet Q e z → Q z k → z=e)
    (ky : M k y) (still : sx_quiet Q k y) (fixed : rb_still Q e) :
    (∀ x, Q k x → x=e ∨ Q x e) ∧ ex_few Q (Q k) := by
  have either (x : X) (kx : Q k x) : x=e ∨ Q x e := by
    rcases mt_decide sym step self x with ⟨a,ra,xa⟩|q
    · obtain ⟨_,_,p,u⟩ := axes _ ra
      exact .inr (sym _ _ ((fixed _ _ p _ u x).mpr (sym _ _ xa)))
    exact .inl (pin _ q (sym _ _ kx))
  refine ⟨either,?_⟩
  intro u v w ku kv kw
  have joint {a b : X} (ka : Q k a) (kb : Q k b) (ae : Q a e) (be : Q b e) : SameRow Q a b :=
    mt_mv_cross sym step turn axes self pin ky still
      ⟨_,.inl rfl,fun _ => Iff.rfl⟩ ⟨_,.inl rfl,fun _ => Iff.rfl⟩ ae be (sym _ _ ka) (sym _ _ kb)
  rcases either u ku with rfl|ue
  · rcases either v kv with rfl|ve
    · exact .inl (fun _ => Iff.rfl)
    rcases either w kw with rfl|we
    · exact .inr (.inl (fun _ => Iff.rfl))
    exact .inr (.inr (joint kv kw ve we))
  rcases either v kv with rfl|ve
  · rcases either w kw with rfl|we
    · exact .inr (.inr (fun _ => Iff.rfl))
    exact .inr (.inl (joint ku kw ue we))
  exact .inl (joint ku kv ue ve)

/-- If k went to a point quiet at k, the bound of two neighbors per
row would hold everywhere. A common neighbor of k and its image would
then have three distinct neighbors. Without a common neighbor the two
points lie on one line and must have the same row, which is also
impossible. -/
theorem mt_preserved_false (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (self : sx_quiet Q e e) (ek : Q e k)
    (pin : ∀ z, sx_quiet Q e z → Q z k → z=e)
    (ky : M k y) (still : sx_quiet Q k y) : False := by
  have fixed := mt_preserved sym step turn axes self ek pin ky still
  have miss : ¬ Q y e :=
    ((ex_contact_of sym step self).2 _ _ ky).mp (sym _ _ ek) e (.inl rfl)
  obtain ⟨either,few⟩ := mt_mv_small sym step turn axes self pin ky still fixed
  obtain ⟨_,d,ke⟩ := mt_mv_spin sym turn axes fixed k
  have fe := mt_mv_few d.flip ke few
  have r : Radial Q k y := by
    right
    rintro ⟨t,kt,yt⟩
    have te := (either t kt).resolve_left (fun h => miss (h ▸ yt))
    obtain ⟨_,g,dt⟩ := mt_mv_spin sym turn axes fixed t
    rcases mt_mv_few g dt fe e k y te (sym _ _ kt) (sym _ _ yt) with eq|eq|eq
    · exact self e (.inl rfl) ((eq e).mpr (sym _ _ ek))
    · exact still k (.inl rfl) ((eq k).mp ek)
    exact miss ((eq e).mp (sym _ _ ek))
  obtain ⟨_,_,p,u⟩ := ex_orbit sym axes turn
    (show Aligned Q k y from ⟨_,r,fun _ => Iff.rfl⟩)
  exact miss ((rb_still_next sym fixed ek _ _ p _ u e).mp (sym _ _ ek))

end

/-! ## ReturnMeetStillExchange -/
section
open NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e o a b d h m x y z w u v t : X}
open NativeIncidencePlane (Same)
variable {D : X → X → Prop}
variable {M N : X → X → Prop}
variable {G T : X → X → Prop}

/-- Swapping the labelled points exchanges the positive and quiet
classes. Its remaining class is preserved. -/
theorem mt_st_exchange (sym : ∀ x y, Q x y → Q y x) (d : mt_st_dir Q a b)
    (m : Generation.Parallel Q M) (ab : M a b) (ba : M b a) (xy : M x y) :
    (¬ Q x b → ¬ Q y b) ∧ (¬ Q x b → ¬ Same Q a x y) := by
  have na : ¬ Origin Q a := fun h => h a d.1
  have qb := mt_st_quiet sym d d.2.1 d.2.2.1
  have nope (p : ¬ Q x b) : ¬ Q y b ∧ ¬ Same Q a x y := by
    rcases d.2.2.2.2.2.2 x with xa|xb|q
    · have by' := (m.compare na ab xy).mp (rb_shift_meet sym d.1 xa)
      exact ⟨fun yb => d.2.2.1 ((by' b (.inr d.2.2.2.2.1)).mpr yb),
        fun h => d.2.1 ((by' a (.inl rfl)).mpr ((h a (.inl rfl)).mp xa))⟩
    · exact (p xb).elim
    have bx : Same Q a b x := fun t rt =>
      ⟨fun h => (qb _ rt h).elim,fun h => (q _ rt h).elim⟩
    have ya := ((m.compare na ba xy).mp bx a (.inl rfl)).mp d.1
    exact ⟨mt_st_disjoint sym d ya,fun h => q _ (.inl rfl) ((h a (.inl rfl)).mpr ya)⟩
  exact ⟨fun h => (nope h).1,fun h => (nope h).2⟩

/-- Conjugate the exchange to a point in the third class, then
square the product. The resulting motion cycles this direction. -/
theorem mt_st_product (sym : ∀ x y, Q x y → Q y x) (d : mt_st_dir Q a b)
    (m : Generation.Parallel Q M) (ab : M a b) (ba : M b a)
    (n : Generation.Parallel Q N) (tu : N t u) (ut : N u t)
    (tb : Q t b) (off : ¬ Q u b) :
    ∃ G, mt_st_rot Q G ∧ ∀ x y, G x y → ¬ Same Q a x y := by
  obtain ⟨v,uv⟩ := m.total u
  obtain ⟨w,vw⟩ := n.total v
  obtain ⟨z,wz⟩ := m.total w
  have wb : ¬ Q w b := fun hit =>
    (mt_st_exchange sym d m ab ba uv).2 off
      ((n.compare (fun h => h _ d.1) ut vw).mpr (mt_st_both sym d tb hit))
  have zb := (mt_st_exchange sym d m ab ba wz).1 wb
  have motion := mt_st_square sym (chain_parallel n m)
  have tz : Chain (Chain N M) (Chain N M) t z := ⟨v,⟨u,tu,uv⟩,w,vw,wz⟩
  exact ⟨_,motion,mt_st_mobile sym d motion tz (fun h => zb ((h b (.inr d.2.2.2.2.1)).mp tb))⟩

/-- Every loop and its nonloop partner can be exchanged by a
parallel motion, using the same original displacement. -/
theorem mt_st_swap (sym : ∀ x y, Q x y → Q y x) (base : mt_st_dir Q e o)
    (spin : ∀ x, ∃ D y, Bridge Q Q D ∧ D x y ∧ (y=e ∨ y=o))
    (m : Generation.Parallel Q M) (eo : M e o) (oe : M o e) (d : mt_st_dir Q a b) :
    ∃ N, Generation.Parallel Q N ∧ N a b ∧ N b a := by
  obtain ⟨D,y,h,ay,opts⟩ := spin a
  have ye := opts.resolve_right fun y0 => base.2.2.1 (y0 ▸ (h.edge ay ay).mp d.1)
  subst y
  obtain ⟨z,bz,_,rz⟩ := h.ray ay (show Radial Q a b from .inr d.2.2.2.2.1)
  have row := (base.2.2.2.2.2.1 _ rz).resolve_left fun he =>
    d.2.1 ((h.edge bz ay).mpr ((he e).mpr base.1))
  obtain ⟨T,g,fill⟩ := ex_bridge sym h
  have eb := fill _ _ _ ay (fun _ => Iff.rfl)
  have bo := fill _ _ _ bz row
  exact ⟨_,ir_parallel g.flip m,⟨e,o,eb,bo,eo⟩,⟨o,e,bo,eb,oe⟩⟩

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

/-! ## NativeProfileGrid -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Corner)
variable {X Y : Type} {Q : X → X → Prop} {R : Y → Y → Prop} {G : X → Y → Prop}
variable {e f x : X} {a b p : Y}

namespace Bridge
variable (d : Bridge Q R G)
include d

theorem corner (ge : G e a) (gf : G f b) (gx : G x p) (op : Corner Q e f x) :
    Corner R a b p :=
  ⟨d.same ge ge gx op.1,d.same gf gf gx op.2⟩

end Bridge

end Concise.NativeIncidenceDiagram.LocalBook.Profile

/-! ## NativeAreaComputeArithmetic -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw
open Seed Direction Generation
open NativeIncidenceDiagram (Area)
open NativeIncidencePlane (Origin Grid)
variable {X : Type} {Q : X → X → Prop}
variable {e f x y z o u v : X}

def AreaProduct (Q : X → X → Prop) (e f x y z : X) :=
  ∃ o u v, Origin Q o ∧ Grid Q e f x o u ∧ Grid Q e f o y v ∧ Area Q e f u v z

end Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw

/-! ## NativeSeedCubeEquivalent -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
variable {X : Type} {Q : X → X → Prop} {f d k : X}
variable {R : X → X → Prop} {D : X → X → Prop}
universe v₀

namespace Equivalent
variable (g : Equivalent Q R)
include g

private theorem carry_dilation (h : Dilation Q D) : Dilation R D :=
  ⟨h.total,fun d => (g.radial _ _).mp (h.ray d),fun nk same f k =>
    (g.same _ _ _).mp (h.compatible (fun zero => nk ((g.origin _).mp zero))
      ((g.same _ _ _).mpr same) f k)⟩

theorem dilation (D : X → X → Prop) : Dilation Q D ↔ Dilation R D :=
  ⟨g.carry_dilation,g.reverse.carry_dilation⟩

end Equivalent

end Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
