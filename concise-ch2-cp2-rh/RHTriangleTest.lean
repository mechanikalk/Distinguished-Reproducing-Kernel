import RHCycleNorm

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool}
variable {ι : Type} {α β γ δ : ι}
variable {U V Z : ι → ι → X → Prop} {F : (ι → ι → X → Prop) → X → Prop}
variable {A B : ι → X × X} {R : (X × X) → (X × X) → Prop}

variable {A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ : X × X}

/-- Closing the detour via the third point gives exactly the original
    two-edge reading. The equality concerns the whole oriented scalar. -/
def TriangleReturn (Q : X → X → Prop) (e o : X) (A B C : X × X) :=
  ∃ t, GramCross Q e o true A B B A t ∧ CycleTriangle Q e o true A B C t

theorem triangle_insert (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (h : GramCross Q e o true A₁ A₂ A₂ A₁ t) (nt : ¬ SameRow Q t o)
    (nl : ¬ SameRow Q l o) (bc : hs_smul Q e o l A₂ A₃) :
    CycleTriangle Q e o true A₁ A₂ A₃ t := by
  obtain ⟨x,y,ab,ba,xy⟩ := (cycle_pair w pin).mpr ⟨h,nt⟩
  have bb : CycleEdge Q e o true A₂ A₂ e := by
    obtain ⟨d,_,dd,_,nd,_⟩ := ba
    exact ⟨d,d,dd,dd,nd,nd,am_one_left⟩
  have start : CycleTriangle Q e o true A₁ A₂ A₂ t :=
    ⟨x,e,y,x,ab,bb,ba,am_one_right w (ad_axis w xy),xy⟩
  let G := fun p : (X × X) × (X × X) => ∃ i, ¬ SameRow Q i o ∧ hs_smul Q e o i p.1 p.2
  let s := fun p : Subtype G => p.val.1
  let r := fun p : Subtype G => p.val.2
  let a : Subtype G := ⟨(A₁,A₁),e,am_one_live w,am_one_left,am_one_left⟩
  let b : Subtype G := ⟨(A₂,A₂),e,am_one_live w,am_one_left,am_one_left⟩
  let c : Subtype G := ⟨(A₂,A₃),l,nl,bc⟩
  have path := triangle_word (Q:=Q) (e:=e) (o:=o) (α:=a) (β:=b) (γ:=c)
  have move := cycle_scale (A:=s) (B:=r) (sign:=true) (x:=t) w pin path (fun p => p.property)
  exact triangle_cycle.mp (move.mp (triangle_cycle.mpr start))

/-- If the two outer pair readings coincide, exact return forces
    the middle pair to have unit reading, by the triangle norm law. -/
theorem triangle_force (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (pa : ∃ d, hs_form Q e o true A₁ A₁ d ∧ ro_positive Q e o d)
    (pb : ∃ d, hs_form Q e o true A₂ A₂ d ∧ ro_positive Q e o d)
    (pc : ∃ d, hs_form Q e o true A₃ A₃ d ∧ ro_positive Q e o d)
    (ab : GramCross Q e o true A₁ A₂ A₂ A₁ t)
    (ca : GramCross Q e o true A₃ A₁ A₁ A₃ t)
    (tri : CycleTriangle Q e o true A₁ A₂ A₃ t) :
    GramCross Q e o true A₂ A₃ A₃ A₂ e := by
  obtain ⟨i,j,k,l,n,hi,hj,hk,ij,lk,tn⟩ := triangle_norm w pin pa pb pc tri
  have it := gram_unique w pin hi ab
  have kt := gram_unique w pin hk ca
  subst i
  subst k
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,live⟩ := triangle_ratio w tri
  have pos := fan_positive w pa pb (by
    intro z
    obtain ⟨_,_,_,_,mix,_,_,_,_,_,prod,_,nd,td⟩ := hi
    exact aq_live w td live nd ((am_zero w prod).mpr (.inl (hs_unique w mix z)))) hi
  have rt := ad_axis w ij
  have lt := aq_comm w lk rt
  obtain ⟨s,tt,_⟩ := am_total w rt t
  have ns := norm_unique w tn ⟨t,ro_self w pos.1,tt⟩
  have tl := (am_cancel w live lt tt).mpr ns
  have je : j = e := pin (rw_exact pin am_unit) ((am_cancel w live ij (am_one_right w rt)).mpr tl)
  cases je
  exact hj

#print axioms TriangleReturn
#print axioms triangle_insert
#print axioms triangle_force
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
