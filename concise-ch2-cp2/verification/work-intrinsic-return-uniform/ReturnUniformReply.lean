import ReturnUniformCriterion

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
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


variable {L A B : X → X → X → Prop}

/-- Compute a pair on the rows using a productive reply to the sparse
    seed and the row operation on that reply. Carry both tables back
    to the original names. No power, sign formula or arithmetic is
    supplied by the two candidate tables. -/
def uf_reply (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) :=
  ∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop) (E O : Y)
    (T : Y → Y → Y → Prop), Bridge Q R G ∧ (∀ x y, SameRow R x y → x=y) ∧
    G e E ∧ G o O ∧ FullReply (kp_seed R E O) T ∧
    ir_carry G K T ∧ ir_carry G L (sh_table T)

/-- A row presentation is constructed from the geometry. Any other
    presentation and any other productive trial yield the same pair. -/
theorem uf_test (h : gr_return Q e o M) :
    uf_reply Q e o K L ↔ Agree K (Dual Q e true) ∧ Agree L (Dual Q e false) := by
  obtain ⟨b,c⟩ := ex_reconstruct (gr_exact.mp h)
  obtain ⟨p,Y,R,G,E,F,O,d,sep,de,dz,st,_⟩ := ir_iff.mp ⟨b,c⟩
  constructor
  · rintro ⟨Z,S,H,i,j,T,r,s,ei,oj,trial,plus,minus⟩
    obtain ⟨k,a,_⟩ := sc_recover.mp (ir_descend r ei oj s b c)
    have base := dg_start.mpr ⟨_,a⟩
    have pos := kp_every base trial
    have neg := (kp_every_accepted base trial).2.2.2
    have dual := ir_carry_dual p (show DistinctAxis S i from fun _ l => s _ _ l) r ei
    constructor
    · intro x y z
      obtain ⟨u,dx⟩ := r.left x
      obtain ⟨v,dy⟩ := r.left y
      obtain ⟨w,dw⟩ := r.left z
      exact (plus dx dy dw).trans ((pos u v w).trans (dual true dx dy dw).symm)
    intro x y z
    obtain ⟨u,dx⟩ := r.left x
    obtain ⟨v,dy⟩ := r.left y
    obtain ⟨w,dw⟩ := r.left z
    exact (minus dx dy dw).trans ((neg u v w).trans (dual false dx dy dw).symm)
  rintro ⟨pos,neg⟩
  obtain ⟨T,trial,_,a⟩ := kp_accepted st
  have t := (kp_every_accepted (dg_start.mpr ⟨_,st⟩) trial.1).2.2.2
  have dual := ir_carry_dual p (show DistinctAxis R E from fun _ l => sep _ _ l) d de
  refine ⟨Y,R,G,E,O,T,d,sep,de,dz,trial.1,?_,?_⟩
  · intro x y z u v w dx dy dw
    exact (pos x y z).trans ((dual true dx dy dw).trans (a u v w).symm)
  intro x y z u v w dx dy dw
  exact (neg x y z).trans ((dual false dx dy dw).trans (t u v w).symm)

/-- Equal output labels on the compact side already pin the mark. -/
theorem uf_equal (h : gr_return Q e o M) (j : gr_return Q a b N)
    (r : uf_reply Q e o K L) (s : uf_reply Q a b A B) :
    (Agree K A ↔ a=e) ∧ (a=e → Agree L B) := by
  obtain ⟨k,l⟩ := (uf_test h).mp r
  obtain ⟨u,v⟩ := (uf_test j).mp s
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro g
    obtain ⟨p,t⟩ := ex_reconstruct (gr_exact.mp h)
    obtain ⟨q,w⟩ := ex_reconstruct (gr_exact.mp j)
    exact ir_unit p t q w fun x y z =>
      (k x y z).symm.trans ((g x y z).trans (u x y z))
  · rintro rfl
    exact fun x y z => (k x y z).trans (u x y z).symm
  rintro rfl
  exact fun x y z => (l x y z).trans (v x y z).symm

#print axioms uf_reply
#print axioms uf_test
#print axioms uf_equal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
