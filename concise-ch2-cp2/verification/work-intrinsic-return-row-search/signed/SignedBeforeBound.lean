import SignedUnitBound
import ReturnDirectionBase

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

/-- Compare the actual readings, with unchanged output labels.
    A contact is detected by an output that has a constant row.
    Either order of the two inputs can supply it. -/
theorem hs_before_links (same : dr_pair K H J) (xu : H x u) (yv : J y v) :
    Links K x y ↔ Links K u v := by
  constructor
  · rintro (⟨z,w,k,r⟩|⟨z,w,k,r⟩)
    · exact .inl ⟨z,w,(same.2.2 xu yv z).1.mp k,r⟩
    exact .inr ⟨z,w,(same.2.2 xu yv z).2.mp k,r⟩
  rintro (⟨z,w,k,r⟩|⟨z,w,k,r⟩)
  · exact .inl ⟨z,w,(same.2.2 xu yv z).1.mpr k,r⟩
  exact .inr ⟨z,w,(same.2.2 xu yv z).2.mpr k,r⟩

/-- Compare the old and new values of the constant row. No
    contact at (e,e), sign, arithmetic, valid table, or prescribed
    second direction is needed. -/
theorem hs_before_nonflat (unit : ConstantRow K o e)
    (zero : Origin (Links K) o)
    (same : ∀ H, pmv_pair (Links K) H Eq → ∀ x u, H x u → ∀ y z, K x y z ↔ K u y z) :
    ¬ ∀ z, Aligned (Links K) e z := by
  intro flat
  obtain ⟨H,p,oe,_⟩ := hs_unit_change zero flat
  have row : ConstantRow K e e := fun y => (same H p o e oe y e).mp (unit y)
  exact zero e (.inl ⟨e,e,unit e,row⟩)

/-- The same test applies to either face. Exact equality on every
    paired evaluation is more than is consumed by the exclusion. -/
theorem hs_before_bound (unit : ConstantRow K o e)
    (zero : Origin (Links K) o)
    (same : ∀ H, pmv_pair (Links K) H Eq → ∀ x u, H x u → ∀ y z, K x y z ↔ K u y z)
    (turn : ∀ x, Links K x e →
      ∃ a V, Bridge (Links K) (Links K) V ∧ V x a ∧ Aligned (Links K) e a)
    (joint : hs_rectangle (Links K) e) (g : hs_col_action (Links K) G) (oe : G o e) :
    (¬ ∀ z, Aligned (Links K) e z) ∧
    ∀ A B C D E, rd_cut (Links K) A B → rd_cut (Links K) B C →
      rd_cut (Links K) C D → rd_cut (Links K) D E → False :=
  hs_unit_bound (fun _ _ h => h.elim Or.inr Or.inl) zero
    (hs_before_nonflat unit zero same) turn joint g oe

/-- Three independent coordinate tests would give just this
    triangular array. The final blank cut is already available. -/
theorem hs_before_triangle (zero : Origin Q o)
    (upper : ∀ A B C D E, rd_cut Q A B → rd_cut Q B C →
      rd_cut Q C D → rd_cut Q D E → False)
    (ax : Q a x) (bx : ¬ Q b x) (ay : Q a y) (by' : Q b y)
    (cy : ¬ Q c y) (az : Q a z) (bz : Q b z) (cz : Q c z)
    (sym : ∀ i j, Q i j → Q j i) : False :=
  upper (fun _ => True) (Q a) (fun t => Q a t ∧ Q b t)
    (fun t => (Q a t ∧ Q b t) ∧ Q c t) (fun _ => False)
    ⟨a,o,True.intro,fun h => zero a (sym _ _ h),
      fun _ => ⟨fun h => ⟨True.intro,h⟩,fun h => h.2⟩⟩
    ⟨b,x,ax,bx,fun _ => Iff.rfl⟩
    ⟨c,y,⟨ay,by'⟩,cy,fun _ => Iff.rfl⟩
    ⟨o,z,⟨⟨az,bz⟩,cz⟩,zero z,fun t => ⟨False.elim,fun h => zero t h.2⟩⟩

#print axioms hs_before_links
#print axioms hs_before_nonflat
#print axioms hs_before_bound
#print axioms hs_before_triangle
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
