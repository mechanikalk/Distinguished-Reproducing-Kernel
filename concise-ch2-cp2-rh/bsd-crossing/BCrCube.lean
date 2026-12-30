import BCrAlign
import BCrRun
import BCrDown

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

/-- The same signed tests for every supported d on one interval. -/
def BCrBand (Q : X → X → Prop) (e o t : X) (G : X → X → Prop) (m n b : X) : Prop :=
  ∀ d x y N v, rc_count Q e o d → ¬ SameRow Q d o →
    (∀ q, CountPrime Q e o q → CountDvd Q e o q d → CountDvd Q e o q t) →
    am_mul Q e o d n x → am_mul Q e o d b y →
    rc_count Q e o N → ¬ SameRow Q N o → Within Q e o x N → Within Q e o N y →
    BOTotal Q e o (BSlSlice Q e o d t G) N v → BEBox Q e o m e N v

/-- One cofactor interval for every exponent pattern on the primes of t. -/
def BCrCube (Q : X → X → Prop) (e o t : X) (G : X → X → Prop) : Prop :=
  ∀ m c l, rc_count Q e o m → ¬ SameRow Q m o → rc_count Q e o c → rc_count Q e o l →
    ∃ n b, rc_count Q e o n ∧ Smaller Q e o c n ∧ IntrinsicSum Q n l b ∧
      BCrBand Q e o t G m n b

theorem bcr_cube (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (fade : BOFades Q e o G j) : BCrCube Q e o t G := by
  intro m c l hm nm hc hl
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have rough := bsp_rough_data w data ht nt
  have early := (bsl_layer w hA hB mask path ht nt).mpr fade
  obtain ⟨k,hk,nk,align⟩ := bcr_align w hA hB mask path ht nt hm nm
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨p,two⟩ := plus e e
  have hp := rc_succ (count_one w) two
  obtain ⟨q,pl⟩ := plus p l
  obtain ⟨a,b,ha,ca,ab,good⟩ := bcr_run w rough (bcr_descend w rough early)
    (bex_descend w rough early) k c q hk nk hc (count_add w hp hl pl)
  obtain ⟨n,ap⟩ := plus a p
  have hb := count_add w ha (count_add w hp hl pl) ab
  refine ⟨n,b,count_add w ha hp ap,bh_up w ca ⟨p,hp,ap⟩,defect_assoc w ap pl ab,?_⟩
  intro d x y N v hd nd dt dn db hN nN xn ny hit
  refine align a p n ha two ap d x N v hd nd dt dn hN nN xn hit ?_
  rintro r u hr ar ⟨s,_,_,ds,sN,_⟩ obs
  have rb := be_order w hd nd hr hb ds db (within_trans w sN ny)
  obtain ⟨y,ku,_⟩ := am_total w (cd_axis w hk) u
  obtain ⟨z,_,rr⟩ := cd_mul w hr hr
  exact ⟨y,z,z,ku,rr,am_one_left,good r u y z hr ar rb obs ku rr⟩

#print axioms BCrBand
#print axioms BCrCube
#print axioms bcr_cube
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
