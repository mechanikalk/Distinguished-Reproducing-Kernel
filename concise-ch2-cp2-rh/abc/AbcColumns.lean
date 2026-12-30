import AbcLayout
import AbcIndices
import AbcRadix

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

variable {A B C E F G H I J K L N R S T U V W Y Z : X}

/-- The weighted sum of leading positions for a term must be at
    most j. Its unweighted sum v counts digits after leading ones. -/
def AbcColumn (Q : X → X → Prop) (e o B l j a i v : X) : Prop :=
  ∃ u, AbcLayout Q e o B l a i u v ∧ Within Q e o u j

def AbcColumns (Q : X → X → Prop) (e o B l j a b c s v : X) : Prop :=
  ∃ i p q t x y z r, AbcColumn Q e o B l j a i x ∧ AbcColumn Q e o B l j b p y ∧
    AbcColumn Q e o B l j c q z ∧ am_mul Q e o i p t ∧ am_mul Q e o t q s ∧
    IntrinsicSum Q x y r ∧ IntrinsicSum Q r z v

theorem abc_column_exists (w : rw_marked Q e o f M D P)
    (hB : rc_count Q e o B) (eB : Smaller Q e o e B)
    (bp : rpow_at Q e o B j p) (ap : Within Q e o a p)
    (g : AbcGroups Q e o l a i) : ∃ v, AbcColumn Q e o B l j a i v := by
  obtain ⟨u,v,layout⟩ := abc_layout_exists w hB eB g
  obtain ⟨⟨_,x,bx,xa⟩,_⟩ := abc_layout_bounds w hB eB layout
  exact ⟨v,u,layout,(abc_index_order w hB eB bx bp).mpr (within_trans w xa ap)⟩

theorem abc_columns_exists (w : rw_marked Q e o f M D P)
    (hB : rc_count Q e o B) (eB : Smaller Q e o e B)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) (sum : IntrinsicSum Q a b c)
    (bp : rpow_at Q e o B j p) (cp : Within Q e o c p)
    (g : AbcFactorTriple Q e o l a b c s) : ∃ v, AbcColumns Q e o B l j a b c s v := by
  obtain ⟨i,m,q,t,gi,gm,gq,im,tq⟩ := g
  obtain ⟨x,ax⟩ := abc_column_exists w hB eB bp (within_trans w ⟨b,hb,sum⟩ cp) gi
  obtain ⟨y,by'⟩ := abc_column_exists w hB eB bp (within_trans w ⟨a,ha,an_swap w sum⟩ cp) gm
  obtain ⟨z,cz⟩ := abc_column_exists w hB eB bp cp gq
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨r,xy⟩ := plus x y
  obtain ⟨v,rz⟩ := plus r z
  exact ⟨v,i,m,q,t,x,y,z,r,ax,by',cz,im,tq,xy,rz⟩

/-- The recovered second product has a common lower and upper
    power reading. The difference of the indices counts all slots. -/
theorem abc_columns_bounds (w : rw_marked Q e o f M D P)
    (hB : rc_count Q e o B) (eB : Smaller Q e o e B)
    (lp : IntrinsicSum Q l l p) (pq : IntrinsicSum Q p l q)
    (cols : AbcColumns Q e o B l j a b c s v) :
    AbcFactorTriple Q e o l a b c s ∧ AbcDigitProduct Q e o B s v q := by
  obtain ⟨i,m,k,t,x,y,z,r,⟨_,A,_⟩,⟨_,C,_⟩,⟨_,E,_⟩,im,tk,xy,rz⟩ := cols
  have left := abc_digit_product_mul w hB (abc_layout_bounds w hB eB A).2
    (abc_layout_bounds w hB eB C).2 im xy lp
  exact ⟨⟨i,m,k,t,abc_layout_groups A,abc_layout_groups C,abc_layout_groups E,im,tk⟩,
    abc_digit_product_mul w hB left (abc_layout_bounds w hB eB E).2 tk rz pq⟩

/-- The exponent k is one less than the scale d. There are q=3l
    leading digits, so v+q<k means even counting a slot for the
    common base, the description uses fewer than d counts. -/
def AbcShort (Q : X → X → Prop) (e o k a b c : X) : Prop :=
  ∃ d j B l p q s v z, IntrinsicSum Q k e d ∧ IntrinsicSum Q d e j ∧
    AbcScale Q e o d c B ∧ IntrinsicSum Q l l p ∧ IntrinsicSum Q p l q ∧
    AbcColumns Q e o B l j a b c s v ∧ IntrinsicSum Q v q z ∧ Smaller Q e o z k

/-- The bound is common to all admissible bases, slot counts,
    leading positions, digits and terms at the given index. -/
def AbcDigitBound (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ k, rc_count Q e o k → (¬ SameRow Q k o) →
    ∃ h, rc_count Q e o h ∧ (¬ SameRow Q h o) ∧
      ∀ a b c, rc_count Q e o a → rc_count Q e o b → (¬ SameRow Q a o) →
        (¬ SameRow Q b o) → CountCoprime Q e o a b → IntrinsicSum Q a b c →
        AbcShort Q e o k a b c → Within Q e o c h

#print axioms AbcColumn
#print axioms AbcColumns
#print axioms abc_column_exists
#print axioms abc_columns_exists
#print axioms abc_columns_bounds
#print axioms AbcShort
#print axioms AbcDigitBound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
