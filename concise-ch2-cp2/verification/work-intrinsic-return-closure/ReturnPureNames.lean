import ReturnPurePair
import ReturnPureCarry
import ReturnPureSolution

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


variable {W : X → Y → Prop} {z₁ z₂ u₁ v₁ w₁ x₁ y₁ r₁ : X}
variable {z₁' z₂' u₁' v₁' w₁' x₁' y₁' r₁' j'₁ : Y}
variable {Z' : Type} {S : Z' → Z' → Prop} {E' F' O' : Z'}
variable {D₁ : X → Z → Prop} {D₂ : Y → Z' → Prop}

/-- Compare the names of points in the two generated charts. The original
    names can be repeated. Both comparisons have exactly the same domains
    and ranges, and are distinguishable on an actual pair of names. -/
theorem pure_names (s : Start P i' j' o') (r : cor_roots P i' j')
    (t : Start S E' F' O') (v : cor_roots S E' F')
    (left : ∀ x, ∃ y, D₁ y x) (right : ∀ y, ∃ x, D₂ x y)
    (l : ∀ {x a b}, D₁ x a → D₁ x b → a=b) (m : ∀ {x a b}, D₂ x a → D₂ x b → a=b)
    (u : D₁ e i') (w : D₂ E E')
    (k : ir_carry D₁ K (rf_value P (Deflect P i') i'))
    (d : ir_carry D₁ L (rf_partner P (Deflect P i') i'))
    (p : ir_carry D₂ C (rf_value S (Deflect S E') E'))
    (q : ir_carry D₂ D' (rf_partner S (Deflect S E') E')) :
    let U := idc_pull P i' j' o' D₁
    let V := idc_pull S E' F' O' D₂
    let ok := fun (B : X → Y → Prop) => B e E ∧
      (∀ x, U x ↔ ∃ y, B x y) ∧ (∀ y, V y ↔ ∃ x, B x y) ∧ ir_carry B K C ∧ ir_carry B L D'
    ∃ B H, ok B ∧ ok H ∧ ∃ x y, B x y ∧ ¬ H x y := by
  let rel := fun (A : Z → Z' → Prop) (x : X) (y : Y) =>
    ∃ a b, D₁ x a ∧ D₂ y b ∧ gp_grid P i' j' S E' F' A a b
  have h := pure_law s r
  have g := pure_law t v
  have pass {A : Z → Z' → Prop} (a : cor_plane_axes P i' j' o' S E' F' O' A) :
      rel A e E ∧
      (∀ x, idc_pull P i' j' o' D₁ x ↔ ∃ y, rel A x y) ∧
      (∀ y, idc_pull S E' F' O' D₂ y ↔ ∃ x, rel A x y) ∧
      ir_carry (rel A) K C ∧ ir_carry (rel A) L D' := by
    obtain ⟨xdom,ydom,unit,_⟩ := cor_axes_graph h s g t a
    obtain ⟨fst,snd⟩ := pure_carry s h t g a
    refine ⟨⟨_,_,u,w,unit⟩,?_,?_,?_,?_⟩
    · intro x
      constructor
      · rintro ⟨i,xi,ci⟩
        obtain ⟨j,v⟩ := (xdom i).mp ci
        obtain ⟨y,yj⟩ := right j
        exact ⟨y,i,j,xi,yj,v⟩
      rintro ⟨_,i,j,xi,_,ij⟩
      exact ⟨i,xi,(xdom i).mpr ⟨j,ij⟩⟩
    · intro y
      constructor
      · rintro ⟨j,yj,cj⟩
        obtain ⟨i,v⟩ := (ydom j).mp cj
        obtain ⟨x,xi⟩ := left i
        exact ⟨x,i,j,xi,yj,v⟩
      rintro ⟨_,i,j,_,yj,ij⟩
      exact ⟨j,yj,(ydom j).mpr ⟨i,ij⟩⟩
    · rintro _ _ _ _ _ _ ⟨_,_,i,j,x⟩ ⟨_,_,b,c,y⟩ ⟨_,_,e,f,z⟩
      exact (k i b e).trans ((fst x y z).trans (p j c f).symm)
    rintro _ _ _ _ _ _ ⟨_,_,i,j,x⟩ ⟨_,_,b,c,y⟩ ⟨_,_,e,f,z⟩
    exact (d i b e).trans ((snd x y z).trans (q j c f).symm)
  obtain ⟨A,B,a,b,_,_,_,⟨i,j,_,_,_,_,_,_,ij,_,no⟩,_⟩ := pure_pair s r t v
  obtain ⟨x,xi⟩ := left i.val
  obtain ⟨y,yj⟩ := right j.val
  refine ⟨_,_,pass a,pass b,x,y,⟨_,_,xi,yj,ij⟩,?_⟩
  rintro ⟨_,_,xk,yl,kl⟩
  apply no
  change gp_grid P i' j' S E' F' B i.val j.val
  exact (l xk xi) ▸ (m yl yj) ▸ kl

/-- Two literal inputs suffice. Both recovered tables are respected by
    both distinct correspondences, on the same subsets of original names. -/
theorem pure_common (a : Concise.ContactInput.datum Q) (b : Concise.ContactInput.datum R) :
    ∃ e K L E C D, ∃ (U : X → Prop) (V : Y → Prop), rf_solution Q e K L ∧ rf_solution R E C D ∧
      (let ok := fun (B : X → Y → Prop) => B e E ∧
        (∀ x, U x ↔ ∃ y, B x y) ∧ (∀ y, V y ↔ ∃ x, B x y) ∧ ir_carry B K C ∧ ir_carry B L D
       ∃ B H, ok B ∧ ok H ∧ ∃ x y, B x y ∧ ¬ H x y) := by
  obtain ⟨e,_,_,fr,_⟩ := sgl_literal.mp a
  obtain ⟨E,_,_,fr',_⟩ := sgl_literal.mp b
  obtain ⟨K,L,_,_,_,_,_,_,sol,s,r,u,_,l,side,f,k⟩ := pure_marked a fr
  obtain ⟨C,D,_,_,_,_,_,_,out,t,v,w,_,m,face,g,p⟩ := pure_marked b fr'
  obtain ⟨x,y⟩ := k _ f
  obtain ⟨i,j⟩ := p _ g
  exact ⟨e,K,L,E,C,D,_,_,sol,out,
    pure_names s r t v (side.elim (fun d => d.right) (fun d => d.right))
      (face.elim (fun d => d.right) (fun d => d.right)) l m u w x y i j⟩

#print axioms pure_names
#print axioms pure_common
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
