import BranchPositivePower

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q M D P R S T : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c d n t u v x y z : X}

/-- One extra local return followed by the product with the transpose
    yields exactly the positive solution at the preceding depth.
    Every possible extra return has this property. -/
theorem branch_extract (w : rw_marked Q e o f M D P) (ee : Q e e)
    (supply : ∀ x, Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ i, Contact.A Q e i →
        (S x i ↔ ReadThrough Q T (ReadThrough Q S T) e i)) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let flip := fun (A : X → X → Prop) i j => A j i
    let diag := fun A => ReadThrough Q A (flip A)
    let pos := fun A => SameViews Q A ∧ ∃ z, A z z
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let magnitude := fun A i j => ∃ B, root A B ∧ diag B i j
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    ∀ t n d m, IntrinsicSum Q e e t → rpow_at Q e o t n d → IntrinsicSum Q d d m →
      ∀ R, SameViews Q R →
        (∃ T, level m R T) ∧
        (∀ T, level m R T → ∀ U, (pos U ∧ level d (magnitude R) U) ↔ equal (diag T) U) ∧
        (pos R → ∀ U, (pos U ∧ level d R U) ↔
          ∃ T, level m R T ∧ equal (diag T) U) := by
  intro equal move flip diag pos root magnitude stage level t n d m two power dd R r
  have hd := (branch_power_cancel w two power).1
  have law := (branch_magnitude_product w ee supply).1
  have mag := branch_magnitude w ee supply
  have existsT : ∃ T, level m R T := by
    obtain ⟨x,axis,live,ex,_⟩ := branch_lift w ee r
    obtain ⟨forward,path⟩ := branch_path w ee two supply
    obtain ⟨U,h⟩ := path n d power x axis live
    obtain ⟨T,out,_⟩ := (forward d m hd dd x U).mp h
    exact ⟨T,r,x,ex,out⟩
  have result (T : X → X → Prop) (h : level m R T) (U : X → X → Prop) :
      (pos U ∧ level d (magnitude R) U) ↔ equal (diag T) U := by
    obtain ⟨_,x,ex,hx⟩ := h
    obtain ⟨s,sq⟩ := ((branch_feedback w two).2.2 d m hd dd x T).mp hx
    have lev : level d R (ReadThrough Q T T) := ⟨r,x,ex,sq⟩
    have lifted := branch_read_power w ee magnitude law d R _ lev
    have fixed := (mag _ sq.1).2.2.1 T ⟨s,fun _ _ => Iff.rfl⟩
    have p := (branch_transport w ee T s).1
    have shift {A B : X → X → Prop} (l : level d (magnitude R) A) (eq : equal A B) :
        level d (magnitude R) B := by
      obtain ⟨ok,y,ey,a,b,eb,by'⟩ := l
      exact ⟨ok,y,ey,views_congr a eq,b,fun j => (eq e j).symm.trans (eb j),by'⟩
    have out := shift lifted (B:=diag T) (fun i j => (fixed i j).symm)
    constructor
    · rintro ⟨u,lu⟩
      exact branch_positive_unique w ee t n d two power _ _ _ out lu p u
    intro eq
    obtain ⟨z,hz⟩ := p.2
    exact ⟨⟨views_congr p.1 eq,z,(eq z z).mp hz⟩,shift out eq⟩
  refine ⟨existsT,result,?_⟩
  intro h U
  have eq := (mag R r).2.2.2.2.mp h.2
  constructor
  · rintro ⟨u,_,x,ex,a⟩
    obtain ⟨T,ht⟩ := existsT
    exact ⟨T,ht,(result T ht U).mp ⟨u,(law.1 R r).1,x,fun j => (eq e j).trans (ex j),a⟩⟩
  rintro ⟨T,ht,same⟩
  obtain ⟨u,_,x,ex,a⟩ := (result T ht U).mpr same
  exact ⟨u,r,x,fun j => (eq e j).symm.trans (ex j),a⟩

#print axioms branch_extract
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
