import BMcInduct

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {G : X → X → Prop} {A B h : X}

/-- One exclusion product works for every period supported on
    remaining primes at which this row is nonzero. -/
def BMcReady (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (s : X) : Prop :=
  ∀ t m, rc_count Q e o t → ¬ SameRow Q t o → BSpAvoid Q e o s t →
    (∀ p, CountPrime Q e o p → CountDvd Q e o p t → ∀ x, G p x → ¬ SameRow Q x o) →
    BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o t m → BMcAt Q e o G s t m

/-- Include the mask and both finite cutoffs before choosing a period.
    Every nonzero multiple keeps these same exclusions. -/
theorem bmc_ready (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    ∃ b, rc_count Q e o b ∧ ¬ SameRow Q b o ∧
      ∀ s, rc_count Q e o s → ¬ SameRow Q s o → CountDvd Q e o b s → BMcReady Q e o G s := by
  have plus := (an_group w).reversible.toProbeSum.total
  have hh := ((bu_mask w hA hB).2 h mask).1
  have hi := (bo_layer w (bu_reading w hA hB mask).1 path).1
  obtain ⟨J,hJ,ii⟩ := cd_mul w hi hi
  obtain ⟨d,jd⟩ := plus J e
  obtain ⟨l,dl⟩ := plus d d
  have hd := rc_succ hJ jd
  have hl := count_add w hd hd dl
  obtain ⟨n,hn,column⟩ := bmc_column w hA hB mask path
  obtain ⟨u,ln⟩ := plus l n
  obtain ⟨a,ha,na,cover⟩ := count_common_multiple w (count_add w hl hn ln)
  obtain ⟨b,hb,ah⟩ := cd_mul w ha hh
  refine ⟨b,hb,aq_live w ah na nh,?_⟩
  intro s hs ns bs t m ht nt avoid live scan
  have div : CountDvd Q e o h s := cd_trans w ⟨a,ha,aq_comm w ah (cd_axis w hh)⟩ bs
  have all : ∀ p, CountPrime Q e o p → Within Q e o p u → CountDvd Q e o p s :=
    fun p hp pu => cd_trans w (cover p hp.1 hp.2.1 pu) (cd_trans w ⟨h,hh,ah⟩ bs)
  have cut : ∀ p, CountPrime Q e o p → Within Q e o p l → CountDvd Q e o p s :=
    fun p hp pl => all p hp (within_trans w pl ⟨n,hn,ln⟩)
  refine bmc_induct w hA hB mask path ii jd dl ht nt s m hs ns div cut avoid ?_ scan
  intro p hp pt
  have miss := avoid p hp pt
  refine column p hp (fun ph => miss (cd_trans w ph div)) ?_ (live p hp pt)
  rcases bsp_compare w hn (.inl hp.1) with np|⟨r,hr,_,pr⟩
  · exact np
  exact (miss (all p hp (within_trans w ⟨r,hr,pr⟩ ⟨l,hl,an_swap w ln⟩))).elim

#print axioms BMcReady
#print axioms bmc_ready
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
