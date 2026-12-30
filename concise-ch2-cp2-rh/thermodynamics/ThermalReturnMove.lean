import ThermalReturnLocal
import ThermalReturnAdvance
import ThermalReturnDrop
import ThermalRatioExchange

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- A positive passage produces an actual reading with a larger
    outer radius and temperature, a smaller contact radius and
    temperature, and a smaller weighted energy. This applies to
    arbitrary input collections, even when no peak exists. -/
theorem thermal_return_move (w : rw_marked Q e o f M D₀ P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (four : am_mul Q e o r r c) (six : am_mul Q e o s r g)
    (nine : am_mul Q e o s s d) (half : am_mul Q e o r B e)
    {R' V' : X → Prop} (run : PairPass Q e o K L R' V')
    (hx : R' x) (read : DiagonalEnergy Q e o K L r s x m p T S E) :
    ∃ y n q T' S' E', V' y ∧ DiagonalEnergy Q e o K L r s y n q T' S' E' ∧
      ro_less Q e o m n ∧ ro_less Q e o q p ∧ ro_less Q e o T T' ∧
      ro_less Q e o S' S ∧ ro_less Q e o B E' ∧ ro_less Q e o E' E := by
  obtain ⟨_,xx,_⟩ := ap_total w x x
  obtain ⟨em,_,mp,_,_,⟨b,_,xb,bb,_⟩,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,
    ⟨_,ma,ra⟩,_,_,_,sf,zc,bx,_,lx,_⟩ :=
    thermal_return_local w ee kc lp two three four six nine half xx read
  obtain ⟨y,_,vy,yy,_,higher⟩ := thermal_return_advance w kc run hx xb bb
  obtain ⟨n,q,T',S',E',other⟩ := thermal_return_reading w ee kc lp two three y
  obtain ⟨en,_,nq,_,_,⟨_,_,yd,dd,_⟩,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,
    ⟨_,nb,rb⟩,_,_,_,sk,vc,by',py,ky,_⟩ :=
    thermal_return_local w ee kc lp two three four six nine half yy other
  obtain ⟨_,mh,hn⟩ := higher _ _ yd dd
  have mn := thermal_strict_weak w (roc_next w mh) hn
  have pm := (ro_pos_iff w).mpr (thermal_strict_weak w ((ro_pos_iff w).mp (ro_unit w)) em)
  have qp := thermal_contact_order w pm mn mp nq
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have ps := ro_rise w pr.1 (ro_unit w) three
  have pa := ro_rise w pm.1 (inverse_positive w pm mp) ma
  have pf := ro_rise w pr.1 pa ra
  have pl := ro_rise w (ro_times w ps pf sf).1 (ro_times w pr pr four) zc
  obtain ⟨_,lt⟩ := thermal_return_drop w two three em mp ma ra sf zc lx en nq nb rb sk vc ky mh hn py pl
  refine ⟨y,n,q,T',S',E',vy,other,mn,qp,?_,?_,⟨_,py,by'⟩,(thermal_translate w by' bx).mp lt⟩
  · obtain ⟨_,_,_,_,_,_,_,_,_,⟨_,_,_,_,_,_,_,out,_⟩,_⟩ := read
    obtain ⟨_,_,_,_,_,_,_,_,_,⟨_,_,_,_,_,_,_,out',_⟩,_⟩ := other
    exact (thermal_mode_radius_order w two out out').1.mp mn
  obtain ⟨_,_,_,_,_,_,_,_,_,_,⟨_,_,_,_,_,_,_,inside,_⟩,_⟩ := read
  obtain ⟨_,_,_,_,_,_,_,_,_,_,⟨_,_,_,_,_,_,_,inside',_⟩,_⟩ := other
  exact (thermal_mode_radius_order w two inside' inside).1.mp qp

#print axioms thermal_return_move
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
