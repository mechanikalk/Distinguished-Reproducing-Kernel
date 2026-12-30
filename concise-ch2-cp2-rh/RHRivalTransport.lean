import RHRivalMove

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}


variable {J : X → X}

theorem rival_paired (s : ∀ x y, Q x y → Q y x) (t : ∀ x y, R x y → R y x)
    (back : ∀ x, J (J x) = x) (col : ∀ x y, Q x y ↔ R x (J y)) (p : Contact.Paired Q H G) :
    Contact.Paired R H (fun x y => G (J x) (J y)) := by
  have dir := rival_axis back col
  have probe := rival_probes s t back col
  refine ⟨⟨p.1.1,p.1.2.1,?_⟩,⟨?_,?_,?_⟩,?_⟩
  · intro x y xy k
    exact (dir k x).symm.trans ((p.1.2.2 xy k).trans (dir k y))
  · intro x
    obtain ⟨y,xy⟩ := p.2.1.1 (J x)
    refine ⟨J y,?_⟩
    change G (J x) (J (J y))
    rw [back]
    exact xy
  · intro y
    obtain ⟨x,xy⟩ := p.2.1.2.1 (J y)
    refine ⟨J x,?_⟩
    change G (J (J x)) (J y)
    rw [back]
    exact xy
  · intro x y xy k
    exact (probe k x).symm.trans ((p.2.1.2.2 xy (J k)).trans (probe k y))
  intro x y u v xu yv
  have rev := rival_swap back col
  exact (rev x y).trans ((p.2.2 xu yv).trans (rev u v).symm)

theorem rival_product_move (s : ∀ x y, Q x y → Q y x) (t : ∀ x y, R x y → R y x)
    (back : ∀ x, J (J x) = x) (col : ∀ x y, Q x y ↔ R x (J y))
    (a : ContactProduct Q x y p z) : ContactProduct R x (J y) p z := by
  have rev := rival_swap back col
  intro k
  apply (rev z k).trans
  apply (a (J k)).trans
  constructor
  · rintro ⟨H,G,u,v,pair,ux,pv,uy,vk⟩
    exact ⟨_,_,u,v,rival_paired s t back col pair,ux,pv,(col _ _).mp uy,(rev _ _).mpr vk⟩
  rintro ⟨H,G,u,v,pair,ux,pv,uy,vk⟩
  exact ⟨_,_,u,v,rival_paired t s back rev pair,ux,pv,(col _ _).mpr uy,(rev _ _).mp vk⟩

theorem rival_column_move (s : ∀ x y, Q x y → Q y x) (t : ∀ x y, R x y → R y x)
    (back : ∀ x, J (J x) = x) (col : ∀ x y, Q x y ↔ R x (J y))
    (a : ContactColumn Q x y u i) : ContactColumn R x (J y) u i := by
  obtain ⟨a,b,c,ua,ab,bc,ci⟩ := a
  exact ⟨a,b,c,rival_product_move s t back col ua,rival_add_move s t back col ab,
    rival_product_move s t back col bc,rival_add_move s t back col ci⟩

theorem rival_minor_move (s : ∀ x y, Q x y → Q y x) (t : ∀ x y, R x y → R y x)
    (back : ∀ x, J (J x) = x) (col : ∀ x y, Q x y ↔ R x (J y))
    (a : ContactMinor Q u v k l p z) : ContactMinor R u v (J k) (J l) p z := by
  obtain ⟨a,b,c,d,h,i,j,m,n⟩ := a
  exact ⟨a,b,c,d,rival_product_move s t back col h,rival_product_move s t back col i,
    rival_product_move s t back col j,rival_product_move s t back col m,rival_add_move s t back col n⟩

theorem rival_test_move (s : ∀ x y, Q x y → Q y x) (t : ∀ x y, R x y → R y x)
    (back : ∀ x, J (J x) = x) (col : ∀ x y, Q x y ↔ R x (J y))
    (a : ContactArea Q x y p z) : ContactArea R x (J y) p z := by
  obtain ⟨u,v,k,l,i,j,r,b,ui,vj,rb,⟨m,bm⟩,c,zc,pc⟩ := a
  exact ⟨u,v,J k,J l,i,j,r,b,rival_column_move s t back col ui,rival_column_move s t back col vj,
    rival_minor_move s t back col rb,⟨J m,(col _ _).mp bm⟩,c,
    rival_minor_move s t back col zc,rival_minor_move s t back col pc⟩

/-- Involutive relabelling of the probes preserves the output points.
    This uses only contact symmetry, including on the relabelled table. -/
theorem rival_area_move (s : ∀ x y, Q x y → Q y x) (t : ∀ x y, R x y → R y x)
    (back : ∀ x, J (J x) = x) (col : ∀ x y, Q x y ↔ R x (J y)) (x y p z : X) :
    ContactArea Q x y p z ↔ ContactArea R x (J y) p z := by
  refine ⟨rival_test_move s t back col,fun h => ?_⟩
  have r := rival_test_move t s back (rival_swap back col) h
  rw [back] at r
  exact r

theorem rival_area_same (s : ∀ x y, Q x y → Q y x) (h : Equivalent Q R) (x y p z : X) :
    ContactArea Q x y p z ↔ ContactArea R x y p z :=
  rival_area_move (Q:=Q) (R:=R) (J:=fun x => x) s (fun i j ij => (h j i).mp (s i j ((h i j).mpr ij)))
    (fun _ => rfl) h x y p z

#print axioms rival_paired
#print axioms rival_product_move
#print axioms rival_column_move
#print axioms rival_minor_move
#print axioms rival_test_move
#print axioms rival_area_move
#print axioms rival_area_same
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
