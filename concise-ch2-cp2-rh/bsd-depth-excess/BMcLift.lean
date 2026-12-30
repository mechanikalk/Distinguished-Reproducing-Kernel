import BMcAt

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
variable {E₀ : X → Prop}

/-- The increase in the weighted scan pays both for removing the prime
    from the unit scan and for the change in the surviving count. -/
theorem bmc_lift (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (hm : rc_count Q e o m)
    (hr : rc_count Q e o r) (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (hk : rc_count Q e o k) (hq : rc_count Q e o q) (nq : ¬ SameRow Q q o)
    (hu : rc_count Q e o u) (hv : rc_count Q e o v)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (left : ∃ c d, am_mul Q e o r u c ∧ am_mul Q e o p a d ∧ Within Q e o c d)
    (right : ∃ i j, am_mul Q e o k b i ∧ am_mul Q e o q v j ∧ Within Q e o i j)
    (old : BMcCmp Q e o t m a b)
    (gain : ∀ h g A B i j, am_mul Q e o r k h → am_mul Q e o p q g →
      am_mul Q e o h h A → am_mul Q e o g g B →
      am_mul Q e o r A i → am_mul Q e o p B j → Within Q e o j i)
    (pt : am_mul Q e o p t s) (rm : am_mul Q e o r m l) :
    BMcCmp Q e o s l u v := by
  intro x y z N uu vv sx ly
  obtain ⟨c,d,ru,pa,cd⟩ := left
  obtain ⟨i,j,kb,qv,ij⟩ := right
  obtain ⟨h,hH,rk⟩ := cd_mul w hr hk
  obtain ⟨g,hG,pq⟩ := cd_mul w hp hq
  obtain ⟨A,hA,hh⟩ := cd_mul w hH hH
  obtain ⟨B,hB,gg⟩ := cd_mul w hG hG
  have ng := aq_live w pq np nq
  obtain ⟨R₀,_,rA⟩ := cd_mul w hr hA
  obtain ⟨P₀,_,pB⟩ := cd_mul w hp hB
  obtain ⟨X₀,hX,tx⟩ := cd_mul w ht (count_mul w hu hu uu)
  obtain ⟨Y₀,hY,my⟩ := cd_mul w hm (count_mul w hv hv vv)
  obtain ⟨Z₀,hZ,AX⟩ := cd_mul w hA hX
  obtain ⟨U₀,hU,BY⟩ := cd_mul w hB hY
  have zu := bmc_link w ht hm hr hp hk hq hu hv ha hb ru pa cd kb qv ij old
    rk pq hh gg uu vv tx my AX BY
  have px := bhc_assoc w pt tx sx
  have ry := bhc_assoc w rm my ly
  have hz := count_mul w hp hX px
  have hn := count_mul w hr hY ry
  obtain ⟨D₀,_,Bz⟩ := cd_mul w hB hz
  obtain ⟨E₀,_,rZ⟩ := cd_mul w hr hZ
  obtain ⟨F₀,_,rU⟩ := cd_mul w hr hU
  have Xp := aq_comm w (am_compose w (aq_comm w pB (cd_axis w hB)) px Bz) (cd_axis w hX)
  have Xr := aq_comm w (am_compose w rA AX rZ) (cd_axis w hX)
  exact be_order w hB (aq_live w gg ng ng) hz hn Bz (packet_commute w ry BY rU)
    (within_trans w (be_mono w hX (gain h g A B R₀ P₀ rk pq hh gg rA pB) Xp Xr)
      (be_mono w hr zu rZ rU))

#print axioms bmc_lift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
