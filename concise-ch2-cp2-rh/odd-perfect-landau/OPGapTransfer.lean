import OPGapTile

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Transfer a complete block of inputs above a prescribed bound.
    At every offset all divisibility readings through m agree, and
    throughout the new block every positive gap exceeds m. -/
theorem op_gap_transfer (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (hb : rc_count Q e o b)
    (hg : rc_count Q e o g) (hx : rc_count Q e o x) :
    ∃ y z, rc_count Q e o y ∧ Smaller Q e o b y ∧ IntrinsicSum Q y g z ∧
      OPGapClear Q e o m y z ∧
      ∀ d, rc_count Q e o d → (¬ SameRow Q d o) → Within Q e o d m →
        CongruentCount Q e o d x y ∧
        ∀ i u v j k p q, rc_count Q e o i →
          IntrinsicSum Q x i u → IntrinsicSum Q y i v →
          am_mul Q e o u u j → am_mul Q e o v v k → IntrinsicSum Q j e p → IntrinsicSum Q k e q →
          (CountDvd Q e o d p ↔ CountDvd Q e o d q) := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨r,hr,nr,all⟩ := count_common_multiple w hm
  obtain ⟨a,rx⟩ := plus r x
  obtain ⟨c,ag⟩ := plus a g
  have hc := count_add w (count_add w hr hx rx) hg ag
  obtain ⟨s,t,hs,bs,sc,clear⟩ := op_gap_interval w hm hb hc
  obtain ⟨l,sa⟩ := plus s a
  obtain ⟨y,hy,sy,yl,xy⟩ := op_gap_tile w hr nr hx hs rx sa
  obtain ⟨z,yg⟩ := plus y g
  have lg := bezout_translate w ag sa sc
  have zt := (op_shift w (an_swap w yg) (an_swap w lg)).mpr yl
  have by' := (op_bound w hy hb).resolve_left (fun yb => read_no_back w bs (within_trans w sy yb))
  refine ⟨y,z,hy,by',yg,?_,?_⟩
  · intro n u v k j hn yn nz
    exact clear n u v k j hn (within_trans w sy yn) (within_trans w nz zt)
  intro d hd nd dm
  have same := crt_restrict w hd nd (all d hd nd dm) xy
  refine ⟨same,?_⟩
  intro i u v j k p q hi xi yi uu vv je ke
  have uv := residue_add_right w hd nd same hi xi yi
  have pq := residue_add_right w hd nd (residue_mul w hd nd uv uv uu vv) (count_one w) je ke
  exact ⟨residue_dvd_transport w hd pq,residue_dvd_transport w hd (residue_symm pq)⟩

#print axioms op_gap_transfer
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
