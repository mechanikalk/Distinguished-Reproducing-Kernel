import RHCompactLabel
import RHBoundLaws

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
variable {A B C E F G H I J N R S T U V W Y Z : X}

/-- Compare the trace of the two mixed entries with twice the original
    diagonal. The witness is the excess in the direction ≥. -/
def WeakLabel (Q : X → X → Prop) (e o f : X) (K : X → X → X → Prop) (a b c : X) :=
  ∃ u v j k x y i m n p t g, am_mul Q e o u a b ∧ am_mul Q e o v a c ∧
    am_star Q e o u j ∧ am_star Q e o v k ∧
    hp_coords Q e o f (e,u,v) x ∧ hp_coords Q e o f (e,j,k) y ∧
    K x x i ∧ K x y m ∧ K y x n ∧ IntrinsicSum Q i i p ∧ IntrinsicSum Q m n t ∧
    IntrinsicSum Q p g t ∧ ro_real_square Q e o g

/-- At a mirror the second diagonal is derived. The gap in the
    direction ≤ is unique, and the opposite inequality forces equality. -/
theorem mirror_bound (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (mir : hs_mirror Q e o f (e,x) (e,y)) (di : K x x i) (ma : K x y a) (mb : K y x b)
    (ii : IntrinsicSum Q i i p) (ab : IntrinsicSum Q a b t) :
    K y y i ∧ ∃ d, (∀ g, IntrinsicSum Q t g p ↔ g = d) ∧
      ro_real_square Q e o d ∧ (d = o ↔ SameRow Q x y) ∧
      ((∃ g, IntrinsicSum Q p g t ∧ ro_real_square Q e o g) ↔ a = i) := by
  obtain ⟨m,xx,mi⟩ := (hs_compact w).mp ((k' _ _ _).mp di)
  have dj := (k' y y i).mpr ((hs_compact w).mpr ⟨m,(hs_mirror_law w true mir mir m).mp xx,mi⟩)
  have cells := compact_cells w k' di dj ma mb
  obtain ⟨d,gap,nd,zero,eq⟩ := cell_trace w pin cells ii ab
  refine ⟨dj,d,gap,nd,zero,eq.trans ⟨fun same => pin (rw_exact pin (cube_input w mi).2)
    (cells.2.2.2.1 same),?_⟩⟩
  intro ai
  have hit : K x y i := by cases ai; exact ma
  obtain ⟨q,r,read⟩ := hs_affine_compact w x y
  have qo := (label_unit w pin k' mir read).mp ⟨i,di,hit⟩
  have col := (exact_column_iff w pin read).mp qo
  have mul := (polar_row_iff w am_unit am_unit).mp col
  obtain ⟨l,_,lx⟩ := mul
  exact am_rev ((affine_multiple w).mp ⟨l,lx⟩)

theorem weak_label_iff (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z) :
    WeakLabel Q e o f K a b c ↔ CompactLabel Q e o f K a b c := by
  constructor
  · rintro ⟨u,v,j,k,x,y,i,m,n,p,t,g,ub,vc,uj,vk,ax,by',di,ma,mb,ii,ab,pg,ng⟩
    have mir : hs_mirror Q e o f (e,x) (e,y) := ⟨u,v,j,k,ax,by',am_star_one,uj,vk⟩
    obtain ⟨_,_,_,_,_,eq⟩ := mirror_bound w pin k' mir di ma mb ii ab
    have mi := eq.mp ⟨g,pg,ng⟩
    exact ⟨u,v,j,k,x,y,i,ub,vc,uj,vk,ax,by',di,by cases mi; exact ma⟩
  rintro ⟨u,v,j,k,x,y,i,ub,vc,uj,vk,ax,by',di,ma⟩
  have mir : hs_mirror Q e o f (e,x) (e,y) := ⟨u,v,j,k,ax,by',am_star_one,uj,vk⟩
  obtain ⟨n,hn,_⟩ := (ac_total w y x).1
  have mb := (k' _ _ _).mpr hn
  have total := (an_group w).reversible.toProbeSum.total
  obtain ⟨p,ii⟩ := total i i
  obtain ⟨t,ab⟩ := total i n
  obtain ⟨_,_,_,_,_,eq⟩ := mirror_bound w pin k' mir di ma mb ii ab
  obtain ⟨g,pg,ng⟩ := eq.mpr rfl
  exact ⟨u,v,j,k,x,y,i,i,n,p,t,g,ub,vc,uj,vk,ax,by',di,ma,mb,ii,ab,pg,ng⟩

#print axioms WeakLabel
#print axioms mirror_bound
#print axioms weak_label_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
