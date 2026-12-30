import BGePick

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
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- The candidate numerator v, its opposite c and the clearing factor u
    use the remaining grid count a after removing the trial marks. -/
def BGeTerms (Q : X → X → Prop) (e o A B p i j : X) (F : X → X → Prop) (v u c : X) : Prop :=
  ∃ a s x d l y, BARead Q e o A B p F a s ∧ IntrinsicSum Q a j x ∧ IntrinsicSum Q x e d ∧
    rc_count Q e o l ∧ IntrinsicSum Q l e p ∧ rpow_at Q e o p j v ∧ rpow_at Q e o l i y ∧
    am_mul Q e o d y u ∧ IntrinsicSum Q v c o

theorem bge_terms (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (ar : Box Q e o A r) (br : Box Q e o B r)
    (hp : CountPrime Q e o p) (wide : BCeWide Q e o r p)
    (list : BCeList Q e o r j F) (hi : rc_count Q e o i) (ij : IntrinsicSum Q i e j) :
    ∃ v u c, BGeTerms Q e o A B p i j F v u c := by
  have hA := be_integer w ar
  have hB := be_integer w br
  obtain ⟨_,⟨_,_,_,pp,grid,_⟩,_⟩ := bu_count w hA hB hp
  obtain ⟨_,a,s,_,_,read,_⟩ := bce_split w hA hB hp hr wide list pp grid
  have grp := an_group w
  obtain ⟨x,aj⟩ := grp.reversible.toProbeSum.total a j
  obtain ⟨d,xe⟩ := grp.reversible.toProbeSum.total x e
  obtain ⟨l,hl,le⟩ := (rc_cases hp.1).resolve_left hp.2.1
  obtain ⟨v,_,pv,_⟩ := rpow_total w (cd_axis w hp.1) (rc_succ hi ij)
  obtain ⟨y,_,ly,_⟩ := rpow_total w (cd_axis w hl) hi
  obtain ⟨c,vc⟩ := grp.reversible.onto v o
  obtain ⟨m,pp',count⟩ := read
  have hx := count_add w (count_read_counts w count).2.1 (rc_succ hi ij) aj
  obtain ⟨u,_,dy⟩ := cd_mul w (rc_succ hx xe) (bmo_count w hl ly)
  exact ⟨v,u,c,a,s,x,d,l,y,⟨m,pp',count⟩,aj,xe,hl,le,pv,ly,dy,vc⟩

#print axioms BGeTerms
#print axioms bge_terms
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
