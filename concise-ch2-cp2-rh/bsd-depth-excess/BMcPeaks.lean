import BMcWitness
import BMcLoss
import BMcCover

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

/-- At the same late index m the absolute total exceeds the square
    by at least k squares. Either the signed magnitude exceeds the
    square or those k squares are lost to cancellation. -/
def BMcPeaks (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (k : X) : Prop :=
  ∀ b, rc_count Q e o b →
    ∃ m a x c r y z, rc_count Q e o m ∧ ¬ SameRow Q m o ∧ Within Q e o b m ∧
      BClLoss Q e o G m a x c ∧ am_mul Q e o m m r ∧ am_mul Q e o k r y ∧
      IntrinsicSum Q y r z ∧ Within Q e o z a ∧ (Smaller Q e o r x ∨ Within Q e o y c)

theorem bmc_peaks (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hk : rc_count Q e o k) (ke : IntrinsicSum Q k e j)
    (two : IntrinsicSum Q e e p) (four : am_mul Q e o p p q)
    (qj : am_mul Q e o q j d) (qt : am_mul Q e o q t g)
    (qg : am_mul Q e o q g h) (hd' : am_mul Q e o h d a)
    (scale : BMcCover Q e o s t a (BSmSize Q e o G)) : BMcPeaks Q e o G k := by
  have hp := rc_succ (count_one w) two
  have np := ri_two_live w two
  have hd := count_mul w (count_mul w hp hp four) (rc_succ hk ke) qj
  have nd := aq_live w qj (aq_live w four np np) (roc_live w hk ke)
  intro b hb
  obtain ⟨n,u,v,hn,nn,bn,scan,dn,le⟩ := bmc_witness w (bmag_size_data w data)
    (fun _ _ _ _ hit => hit.1) hs ns ht nt hd nd two four qt qg hd' scale hb
  obtain ⟨m,A₀,c,x,r,y,nm,loss,mm,kr,⟨z,jr,za⟩,either⟩ :=
    bmc_loss w data hk two four ke qj hn nn scan dn le
  exact ⟨m,A₀,x,c,r,y,z,count_add w hn hn nm,aq_live w ((ri_double w two).mpr nm) np nn,
    within_trans w bn ⟨n,hn,nm⟩,loss,mm,kr,ad_right w (an_group w) ke kr am_one_left jr,
    za,either⟩

#print axioms BMcPeaks
#print axioms bmc_peaks
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
