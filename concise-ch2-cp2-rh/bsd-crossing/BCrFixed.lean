import BCrCube
import BCrUniform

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

/-- Keep the exact interval condition. Only its start is now required
    to stay below one bound as the length varies. -/
def BCrFixed (Q : X → X → Prop) (e o t : X) (G : X → X → Prop) : Prop :=
  ∀ m, rc_count Q e o m → ¬ SameRow Q m o →
    ∃ c, rc_count Q e o c ∧ ∀ l, rc_count Q e o l →
      ∃ n b, rc_count Q e o n ∧ Within Q e o n c ∧ IntrinsicSum Q n l b ∧
        BCrBand Q e o t G m n b

/-- Length N covers N whenever d n ≤ d c ≤ N, because d is positive.
    Thus the starting points need not agree, only their bound does. -/
theorem bcr_fixed (w : rw_marked Q e o f M D P) :
    BCrUniform Q e o t G ↔ BCrFixed Q e o t G := by
  constructor
  · intro bound m hm nm
    obtain ⟨c,hc,all⟩ := bound m hm nm
    refine ⟨c,hc,?_⟩
    intro l _
    obtain ⟨b,cl⟩ := (an_group w).reversible.toProbeSum.total c l
    refine ⟨c,b,hc,bo_inside w,cl,?_⟩
    intro d x y N v hd nd dt dc _ hN nN xn _ hit
    exact all d x N v hd nd dt dc hN nN xn hit
  intro fixed m hm nm
  obtain ⟨c,hc,all⟩ := fixed m hm nm
  refine ⟨c,hc,?_⟩
  intro d x N v hd nd dt dc hN nN xn hit
  obtain ⟨n,b,hn,nc,nb,band⟩ := all N hN
  obtain ⟨s,_,dn⟩ := cd_mul w hd hn
  obtain ⟨y,_,db⟩ := cd_mul w hd (count_add w hn hN nb)
  have sx := be_mono w hd nc dn dc
  have hb := count_add w hn hN nb
  have ny := within_trans w ⟨n,hn,an_swap w nb⟩ (be_mono w hb (be_pos w hd nd)
    (am_one_right w (cd_axis w hb)) (aq_comm w db (cd_axis w hb)))
  exact band d s y N v hd nd dt dn db hN nN (within_trans w sx xn) ny hit

/-- The same equation, mask, depth and actual row on the two sides. -/
theorem bcr_test (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) :
    BOFades Q e o (BUCoeff Q e o A B h) i ↔ BCrFixed Q e o t G := by
  have data := (bu_reading w hA hB mask).1
  have same : BOAgree Q e o (BUCoeff Q e o A B h) (BUCoeff Q e o A B h) :=
    fun n _ _ hn nn => data.2.2 n n _ _ hn nn am_refl
  exact (bo_replace w data data same path am_refl).trans
    ((bcr_uniform w hA hB mask path ht nt).trans (bcr_fixed w))

theorem bcr_bridge (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) :
    BUBSD Q e o ↔ ∀ A B, Whole Q e o A → Whole Q e o B →
      ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o →
      ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
        (BUIndependent Q e o A B i ↔ BCrFixed Q e o t G) := by
  constructor
  · intro claim A B hA hB h mask nh i G path
    exact (claim A B hA hB h mask nh i (bo_layer w (bu_reading w hA hB mask).1 path).1).trans
      (bcr_test w hA hB mask path ht nt)
  intro claim A B hA hB h mask nh i hi
  obtain ⟨G,path⟩ := bo_supply (F := BUCoeff Q e o A B h) hi
  exact (claim A B hA hB h mask nh i G path).trans (bcr_test w hA hB mask path ht nt).symm

#print axioms BCrFixed
#print axioms bcr_fixed
#print axioms bcr_test
#print axioms bcr_bridge
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
