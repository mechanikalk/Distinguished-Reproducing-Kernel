import RHReach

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

variable {A B C E H : X → X → Prop} {S T : X → Prop}

/-- Inclusion of predicates requires no equality of subsets. -/
def Inside (S T : X → Prop) : Prop := ∀ ⦃x⦄, S x → T x

/-- Apply a relation to each point reached so far, retaining all outputs. -/
def Moved (S : X → Prop) (A : X → X → Prop) (y : X) : Prop :=
  ∃ x, S x ∧ A x y

theorem mark_live (w : rw_marked Q e o f M D P) (pair : pmv_pair Q A B)
    (ea : A e a) : ¬ SameRow Q a o := by
  obtain ⟨x,xe⟩ := pair.1.2.1 e
  exact fun ao => am_one_live w ((am_zero w (am_of (am_exact w pair) ea xe)).mpr (.inl ao))

theorem image_entry (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (eq : ∀ z, S z ↔ Gaussian Q e o i z) (pair : pmv_pair Q A B) (ea : A e a) :
    Moved S A y ↔ ∃ x, Gaussian Q e o i x ∧ am_mul Q e o a x y := by
  constructor
  · rintro ⟨x,hx,xy⟩
    exact ⟨x,(eq x).mp hx,am_of (am_exact w pair) ea xy⟩
  rintro ⟨x,hx,xy⟩
  obtain ⟨u,xu⟩ := pair.1.1 x
  have uy := am_congr w (am_of (am_exact w pair) ea xu) xy am_refl am_refl
  have same : u = y := pin (rw_exact pin (am_closed w xy (gaussian_axis w hx))) uy
  subst u
  exact ⟨x,(eq x).mpr hx,xu⟩

/-- A single returned mark tests preservation of the entire reachable set. -/
theorem image_inside (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (eq : ∀ z, S z ↔ Gaussian Q e o i z) (pair : pmv_pair Q A B) (ea : A e a) :
    Inside (Moved S A) S ↔ S a := by
  constructor
  · exact fun sub => sub ⟨e,(eq e).mpr (unit_one w hi).1,ea⟩
  rintro sa y ⟨x,sx,xy⟩
  exact (eq y).mpr (gaussian_mul w hi ((eq a).mp sa) ((eq x).mp sx)
    (am_of (am_exact w pair) ea xy))

/-- No assumption that either image lies inside S. -/
theorem image_order (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ z, S z ↔ Gaussian Q e o i z)
    (pair : pmv_pair Q A B) (ea : A e a) (other : pmv_pair Q C E) (ec : C e c) :
    Inside (Moved S A) (Moved S C) ↔ ∃ u, Gaussian Q e o i u ∧ am_mul Q e o c u a := by
  constructor
  · intro sub
    exact (image_entry w pin eq other ec).mp (sub ⟨e,(eq e).mpr (unit_one w hi).1,ea⟩)
  rintro ⟨u,hu,cu⟩ y ⟨x,sx,xy⟩
  obtain ⟨v,ux,_⟩ := am_total w (gaussian_axis w hu) x
  obtain ⟨z,cv,_⟩ := am_total w (ad_axis w cu) v
  have yz := am_assoc w cu ux (am_of (am_exact w pair) ea xy) cv
  exact (image_entry w pin eq other ec).mpr
    ⟨v,gaussian_mul w hi hu ((eq x).mp sx) ux,am_move w cv am_refl am_refl (am_rev yz)⟩

theorem image_full (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ z, S z ↔ Gaussian Q e o i z)
    (pair : pmv_pair Q A B) (ea : A e a) :
    Inside (Moved S A) S ∧ Inside S (Moved S A) ↔ LatticeUnit Q e o i a := by
  constructor
  · rintro ⟨sub,back⟩
    exact ⟨(eq a).mp ((image_inside w hi eq pair ea).mp sub),
      (image_entry w pin eq pair ea).mp (back ((eq e).mpr (unit_one w hi).1))⟩
  rintro ⟨ha,b,hb,ab⟩
  refine ⟨(image_inside w hi eq pair ea).mpr ((eq a).mpr ha),?_⟩
  intro x sx
  obtain ⟨y,bx,_⟩ := am_total w (gaussian_axis w hb) x
  obtain ⟨z,ay,_⟩ := am_total w (ad_axis w ab) y
  have xz := am_assoc w ab bx am_one_left ay
  exact (image_entry w pin eq pair ea).mpr
    ⟨y,gaussian_mul w hi hb ((eq x).mp sx) bx,am_move w ay am_refl am_refl (am_rev xz)⟩

/-- If a second image is both below and above the first, the ratio is a unit. -/
theorem reverse_factor (w : rw_marked Q e o f M D P)
    (na : ¬ SameRow Q a o) (hb : Gaussian Q e o i b) (ab : am_mul Q e o a b q) :
    (∃ v, Gaussian Q e o i v ∧ am_mul Q e o q v a) ↔ LatticeUnit Q e o i b := by
  have ra := ad_axis w ab
  constructor
  · rintro ⟨v,hv,qv⟩
    obtain ⟨t,bv,_⟩ := am_total w (gaussian_axis w hb) v
    obtain ⟨r,at',_⟩ := am_total w ra t
    have te := (am_cancel w na at' (am_one_right w ra)).mpr (am_rev (am_assoc w ab bv qv at'))
    exact ⟨hb,v,hv,am_move w bv am_refl am_refl te⟩
  rintro ⟨_,v,hv,bv⟩
  obtain ⟨r,qv,_⟩ := am_total w (am_closed w ab (gaussian_axis w hb)) v
  exact ⟨v,hv,am_move w qv am_refl am_refl (am_assoc w ab bv qv (am_one_right w ra))⟩

theorem image_associate (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ z, S z ↔ Gaussian Q e o i z)
    (pair : pmv_pair Q A B) (ea : A e a) (other : pmv_pair Q C E) (ec : C e c) :
    Inside (Moved S A) (Moved S C) ∧ Inside (Moved S C) (Moved S A) ↔
      Associate Q e o i a c := by
  have ac := image_order w pin hi eq pair ea other ec
  have ca := image_order w pin hi eq other ec pair ea
  constructor
  · rintro ⟨sub,back⟩
    obtain ⟨u,hu,au⟩ := ca.mp back
    exact ⟨u,(reverse_factor w (mark_live w pair ea) hu au).mp (ac.mp sub),
      aq_comm w au (gaussian_axis w hu)⟩
  rintro ⟨u,unit,ua⟩
  have au := aq_comm w ua (ad_axis w (am_of (am_exact w pair) ea ea))
  exact ⟨ac.mpr ((reverse_factor w (mark_live w pair ea) unit.1 au).mpr unit),
    ca.mpr ⟨u,unit.1,au⟩⟩

#print axioms mark_live
#print axioms image_entry
#print axioms image_inside
#print axioms image_order
#print axioms image_full
#print axioms reverse_factor
#print axioms image_associate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
