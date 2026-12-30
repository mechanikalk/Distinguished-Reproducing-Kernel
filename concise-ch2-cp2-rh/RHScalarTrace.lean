import RHPlaneTrace
import RHTangentForm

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
variable {A B C E F G H I J S T U V W Y Z : X}
variable {R S : X → X → Prop} {sign : Bool} {N : X}

/-- Trace the signed rank shift on the response side. -/
def RicciRead (Q : X → X → Prop) (e o f : X) (sign : Bool) (x y u j s : X) :=
  ∃ p, FirstResponse Q e o sign x y u p ∧ PlaneTrace Q e o f (RankShift Q e o sign j p) s

/-- Take the second trace using the two columns of the inverse chart operator. -/
def ScalarRead (Q : X → X → Prop) (e o f : X) (sign : Bool) (x y s : X) :=
  ∃ i k a b, ChartBack Q e o sign x y e i ∧ ChartBack Q e o sign x y f k ∧
    RicciRead Q e o f sign x y i e a ∧ RicciRead Q e o f sign x y k f b ∧ IntrinsicSum Q a b s

theorem ricci_read (w : rw_marked Q e o f M D P) (h : TangentPair Q e o sign x y u j a) :
    RicciRead Q e o f sign x y u j s ↔
    ∃ b c, hs_sign Q o sign a b ∧ IntrinsicSum Q b b c ∧ IntrinsicSum Q c b s := by
  obtain ⟨p,first,pj⟩ := h
  constructor
  · rintro ⟨q,second,tr⟩
    have same := metric_unique w ((response_iff w).mp first) ((response_iff w).mp second)
    obtain ⟨b,ab⟩ := hs_sign_total w sign a
    have probe : SignedProbe Q e o sign j q b := ⟨a,ap_compat w pj same am_refl am_refl,ab⟩
    obtain ⟨c,bb,cb⟩ := (trace_rank w probe).mp tr
    exact ⟨b,c,ab,bb,cb⟩
  rintro ⟨b,c,ab,bb,cb⟩
  have probe : SignedProbe Q e o sign j p b := ⟨a,pj,ab⟩
  exact ⟨p,first,(trace_rank w probe).mpr ⟨c,bb,cb⟩⟩

theorem ricci_total (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e y d) (nd : ¬ SameRow Q d o) (u j : X) :
    ∃ s, RicciRead Q e o f sign x y u j s := by
  obtain ⟨a,h⟩ := tangent_total w base nd u j
  obtain ⟨b,ab⟩ := hs_sign_total w sign a
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨c,bb⟩ := add b b
  obtain ⟨s,cb⟩ := add c b
  exact ⟨s,(ricci_read w h).mpr ⟨b,c,ab,bb,cb⟩⟩

theorem trace_sign_sum (w : rw_marked Q e o f M D P)
    (ai : hs_sign Q o sign a i) (bj : hs_sign Q o sign b j) (ab : IntrinsicSum Q a b c) :
    IntrinsicSum Q i j s ↔ hs_sign Q o sign c s := by
  obtain ⟨k,ij,kc⟩ := hp_sign_sum w ai bj ab
  have ck := hs_reverse_sign w kc
  constructor
  · intro h
    have ks := (an_group w).single ij h
    exact hs_sign_scale w ck am_one_left (am_move w am_one_left am_refl am_refl ks)
  intro cs
  exact (ag_rows w am_refl am_refl (hs_sign_unique w ck cs am_refl)).mp ij

theorem ricci_signed (w : rw_marked Q e o f M D P) (h : TangentPair Q e o sign x y u j a)
    (aa : IntrinsicSum Q a a b) (ba : IntrinsicSum Q b a c) :
    RicciRead Q e o f sign x y u j s ↔ hs_sign Q o sign c s := by
  refine (ricci_read w h).trans ⟨?_,?_⟩
  · rintro ⟨r,t,ar,rr,tr⟩
    exact (trace_sign_sum w ((trace_sign_sum w ar ar aa).mp rr) ar ba).mp tr
  intro cs
  obtain ⟨r,ar⟩ := hs_sign_total w sign a
  obtain ⟨t,rr⟩ := (an_group w).reversible.toProbeSum.total r r
  exact ⟨r,t,ar,rr,(trace_sign_sum w ((trace_sign_sum w ar ar aa).mp rr) ar ba).mpr cs⟩

/-- On any regular pair the two inverse columns each contribute signed three. -/
theorem scalar_read (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e y d) (nd : ¬ SameRow Q d o)
    (two : IntrinsicSum Q e e a) (three : IntrinsicSum Q a e b) (six : IntrinsicSum Q b b c) :
    ScalarRead Q e o f sign x y s ↔ hs_sign Q o sign c s := by
  have live := fun h => nd ((hs_zero w base).mpr h)
  have first {i r : X} (ei : ChartBack Q e o sign x y e i) :
      RicciRead Q e o f sign x y i e r ↔ hs_sign Q o sign b r :=
    ricci_signed w ⟨e,(response_iff w).mpr ⟨live,ei⟩,ap_scalar w am_unit⟩ two three
  have second {k t : X} (fk : ChartBack Q e o sign x y f k) :
      RicciRead Q e o f sign x y k f t ↔ hs_sign Q o sign b t :=
    ricci_signed w ⟨f,(response_iff w).mpr ⟨live,fk⟩,trace_basis w⟩ two three
  constructor
  · rintro ⟨i,k,r,t,ei,fk,ir,kt,rt⟩
    exact (trace_sign_sum w ((first ei).mp ir) ((second fk).mp kt) six).mp rt
  intro cs
  obtain ⟨i,ei⟩ := back_total w sign x y e
  obtain ⟨k,fk⟩ := back_total w sign x y f
  obtain ⟨r,br⟩ := hs_sign_total w sign b
  exact ⟨i,k,r,r,ei,fk,(first ei).mpr br,(second fk).mpr br,(trace_sign_sum w br br six).mpr cs⟩

#print axioms RicciRead
#print axioms ScalarRead
#print axioms ricci_read
#print axioms ricci_total
#print axioms trace_sign_sum
#print axioms ricci_signed
#print axioms scalar_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
