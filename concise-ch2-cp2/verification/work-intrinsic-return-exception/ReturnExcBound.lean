import ReturnTransOpposite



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

#print axioms ex_bridge
#print axioms ex_quiet_image
#print axioms ex_quiet_bound
#print axioms ex_three
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
