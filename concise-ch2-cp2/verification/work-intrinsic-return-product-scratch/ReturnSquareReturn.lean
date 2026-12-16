import ReturnSquareTest

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}


/-- For a simultaneous motion it is enough to observe a single
positive comparison again after two iterations. -/
theorem sq_recurrence (g : uc_base Q e o G) (j : sc_pair Q J J)
    (run : ∃ x y z t, J x y ∧ J y z ∧ Q x t ∧ Q z t) :
    ∀ a b c, J a b → J b c → SameRow Q a c := by
  obtain ⟨x,y,z,t,xy,yz,xt,zt⟩ := run
  have st := uc_stage g
  obtain ⟨_,_,_,_,_,trial⟩ := g.2.2.2.2
  have out := co_outside st.1 trial (mt_ne g.2.1 (g.2.2.1 e (.inl rfl)))
  have twice := sc_join j j
  have xz : Chain J J x z := ⟨y,xy,yz⟩
  have eq := ge_touch (ge_same_direction (sc_refl Q) twice rfl xz) xt zt
  intro a b c ab bc
  exact co_faithful st.1 st.2.1 (ex_live_e st.1 g.2.1) st.2.2.2.2 out
    g.2.2.2.1 (sc_refl Q) twice (fun zero => zero t xt) rfl xz eq rfl ⟨b,ab,bc⟩

/-- The commutator J takes the endpoint of D,H to that of H,D.
If J is involutive, then J commutes with D. Crossing two occurrences
of D thus cancels both occurrences of J. -/
theorem sq_cross (g : uc_base Q e o G) (d : sc_pair Q D D) (h : sc_pair Q H H)
    (run : let J := Chain (Reverse (Chain D H)) (Chain H D)
      ∃ x y z t, J x y ∧ J y z ∧ Q x t ∧ Q z t) :
    rs_natural Q (Chain D D) H := by
  let J := Chain (Reverse (Chain D H)) (Chain H D)
  have j : sc_pair Q J J := sc_join (rb_shift_back (sc_join d h)) (sc_join h d)
  have inv := sq_recurrence g j run
  rintro x y u v t ⟨a,xa,au⟩ xy ⟨b,yb,bt⟩ uv
  obtain ⟨c,ac⟩ := h.1.1 a
  obtain ⟨k,ck⟩ := d.1.1 c
  have cb : J c b := ⟨x,⟨a,xa,ac⟩,⟨y,xy,yb⟩⟩
  have vk : J v k := ⟨a,⟨u,au,uv⟩,⟨c,ac,ck⟩⟩
  obtain ⟨l,kl⟩ := j.1.1 k
  exact fun w => ((uc_central g j inv d cb ck kl bt w).symm.trans (inv _ _ _ vk kl w).symm)

/-- Recurrence of the commutator forces the full product test.
The converse recovers a common probe at every occupied row. -/
theorem sq_loops (g : uc_base Q e o G) :
    (∀ D H, sc_pair Q D D → sc_pair Q H H →
      let J := Chain (Reverse (Chain D H)) (Chain H D)
      ∃ x y z t, J x y ∧ J y z ∧ Q x t ∧ Q z t) ↔
      uc_process Q e o G := by
  obtain ⟨_,_,_,_,_,trial⟩ := g.2.2.2.2
  obtain ⟨_,_,_,_,ek,_⟩ := co_ref trial (mt_ne g.2.1 (g.2.2.1 e (.inl rfl)))
  constructor
  · intro test
    apply sq_units g
    intro D H d h
    have a : rs_natural Q (Chain D D) H := by
      intro x y u v t xu xy yt uv
      exact sq_cross g d h (test D H d h) xu xy yt uv
    have s := sc_join d d
    have b : Bridge Q Q (Chain D D) := ⟨s.1.1,s.1.2.1,fun u v => s.2.2 u v⟩
    exact co_of_natural b (sc_join h h) (rs_compose b h a a) ek
  intro result D H d h
  let J := Chain (Reverse (Chain D H)) (Chain H D)
  have j : sc_pair Q J J := sc_join (rb_shift_back (sc_join d h)) (sc_join h d)
  have row : ∀ {x y}, J x y → SameRow Q y x := by
    rintro x y ⟨z,⟨u,zu,ux⟩,v,zv,vy⟩
    exact uc_units result D H d h zu zv vy ux
  obtain ⟨a,ea⟩ := j.1.1 e
  obtain ⟨b,ab⟩ := j.1.1 a
  exact ⟨e,a,b,_,ea,ab,ek,(row ab _).mpr ((row ea _).mpr ek)⟩

/-- The test is made on the original incidence, with no prescribed
unit, polarity or displacement for the commutator. -/
theorem sq_return (h : cf_frame Q e o M) :
    (∀ D H, sc_pair Q D D → sc_pair Q H H →
      let J := Chain (Reverse (Chain D H)) (Chain H D)
      ∃ x y z t, J x y ∧ J y z ∧ Q x t ∧ Q z t) ↔
    (∀ D H, sc_pair Q D D → sc_pair Q H H → co_overlap Q D H) := by
  obtain ⟨sym,A,N,a,b⟩ := cf_marked.mp ⟨M,h⟩
  apply Iff.trans _ (uc_before sym a b).symm
  apply Iff.trans _ (sq_loops b)
  constructor
  · intro test D H d l
    obtain ⟨x,y,z,t,xy,yz,xt,zt⟩ := test D H ((uc_same_actions sym a b).mpr d)
      ((uc_same_actions sym a b).mpr l)
    obtain ⟨s,st⟩ := a.1.2.1 t
    exact ⟨x,y,z,s,xy,yz,⟨t,st,xt⟩,⟨t,st,zt⟩⟩
  intro test D H d l
  obtain ⟨x,y,z,t,xy,yz,⟨u,tu,xu⟩,⟨v,tv,zv⟩⟩ := test D H ((uc_same_actions sym a b).mp d)
    ((uc_same_actions sym a b).mp l)
  obtain ⟨w,wz⟩ := a.1.2.1 z
  exact ⟨x,y,z,u,xy,yz,xu,(a.2.2 wz tu).mp ((a.2.2 wz tv).mpr zv)⟩

#print axioms sq_recurrence
#print axioms sq_cross
#print axioms sq_loops
#print axioms sq_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
