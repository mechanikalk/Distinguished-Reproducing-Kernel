import RHIndexMatrix

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d t x y : X}
variable {ι : Type} {I : ι → Prop} {H : (ι → X → Prop) → X → Prop}
variable {i j : ι} {U F V : ι → ι → X → Prop}

/-- Compose two tables of readings, summing over the middle label. -/
def IndexProduct (Q : X → X → Prop) (e o : X) {ι : Type}
    (H : (ι → X → Prop) → X → Prop) (U F : ι → ι → X → Prop) (i j : ι) (t : X) :=
  H (fun k b => ∃ a c, U i k a ∧ F k j c ∧ am_mul Q e o a c b) t

theorem index_product_axis (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (axis : ∀ i j x, I i → I j → F i j x → Aligned Q e x)
    (_hi : I i) (hj : I j) (entry : IndexProduct Q e o H U F i j x) :
    Aligned Q e x := by
  unfold IndexProduct at entry
  refine index_axis w sum ?_ entry
  rintro k z hk ⟨_,_,_,v,m⟩
  exact am_closed w m (axis k j _ hk hj v)

theorem index_product_single (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (su : ∀ i j x y, I i → I j → U i j x → U i j y → SameRow Q x y)
    (sf : ∀ i j x y, I i → I j → F i j x → F i j y → SameRow Q x y)
    (hi : I i) (hj : I j) (one : IndexProduct Q e o H U F i j x)
    (two : IndexProduct Q e o H U F i j y) : SameRow Q x y := by
  unfold IndexProduct at one two
  refine index_single w sum ?_ one two
  rintro k a b hk ⟨_,_,u,v,p⟩ ⟨_,_,s,t,q⟩
  exact am_congr w p q (su i k _ _ hi hk u s) (sf k j _ _ hk hj v t)

theorem index_product_total (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (au : ∀ i j x, I i → I j → U i j x → Aligned Q e x)
    (tu : ∀ i j, I i → I j → ∃ x, U i j x)
    (tf : ∀ i j, I i → I j → ∃ x, F i j x)
    (hi : I i) (hj : I j) : ∃ x, IndexProduct Q e o H U F i j x := by
  unfold IndexProduct
  refine index_total w sum ?_
  intro k hk
  obtain ⟨a,u⟩ := tu i k hi hk
  obtain ⟨b,v⟩ := tf k j hk hj
  obtain ⟨c,m,_⟩ := am_total w (au i k a hi hk u) b
  exact ⟨c,a,b,u,v,m⟩

/-- The two bracketings give the same reading wherever both are defined.
    Expand each side into the same double sum and exchange the middle labels.
    No choice of a representative table of intermediate products is needed. -/
theorem index_product_assoc (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (sum : IndexSum Q o I H)
    (su : ∀ i j x y, I i → I j → U i j x → U i j y → SameRow Q x y)
    (sf : ∀ i j x y, I i → I j → F i j x → F i j y → SameRow Q x y)
    (sv : ∀ i j x y, I i → I j → V i j x → V i j y → SameRow Q x y)
    (af : ∀ i j x, I i → I j → F i j x → Aligned Q e x)
    (av : ∀ i j x, I i → I j → V i j x → Aligned Q e x)
    (hi : I i) (hj : I j)
    (left : IndexProduct Q e o H (IndexProduct Q e o H U F) V i j x)
    (right : IndexProduct Q e o H U (IndexProduct Q e o H F V) i j y) :
    SameRow Q x y := by
  let T := fun (k l : ι) (z : X) =>
    ∃ a b c p, U i k a ∧ F k l b ∧ V l j c ∧ am_mul Q e o a b p ∧ am_mul Q e o p c z
  have col : H (fun l => H (fun k => T k l)) x := by
    unfold IndexProduct at left
    refine index_map sum left ?_
    rintro l z hl ⟨r,c,uf,v,rc⟩
    refine index_mul w pin sum uf (aq_comm w rc (av l j c hl hj v)) ?_
    rintro k p q hk ⟨a,b,u,f,ab⟩ cp
    exact ⟨a,b,c,p,u,f,v,ab,aq_comm w cp (am_closed w ab (af k l b hk hl f))⟩
  have row : H (fun k => H (T k)) y := by
    unfold IndexProduct at right
    refine index_map sum right ?_
    rintro k z hk ⟨a,r,u,fv,ar⟩
    refine index_mul w pin sum fv ar ?_
    rintro l p q hl ⟨b,c,f,v,bc⟩ ap
    obtain ⟨s,ab,_⟩ := am_total w (ad_axis w ar) b
    exact ⟨a,b,c,s,u,f,v,ab,am_compose w ab bc ap⟩
  refine index_single w sum ?_ ((index_exchange w pin sum sum (U:=T)).mpr col) row
  intro k a b hk one two
  refine index_single w sum ?_ one two
  rintro l r s hl ⟨_,_,_,_,u,f,v,m,n⟩ ⟨_,_,_,_,u',f',v',m',n'⟩
  exact am_congr w n n' (am_congr w m m' (su i k _ _ hi hk u u') (sf k l _ _ hk hl f f'))
    (sv l j _ _ hl hj v v')

#print axioms IndexProduct
#print axioms index_product_axis
#print axioms index_product_single
#print axioms index_product_total
#print axioms index_product_assoc
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
