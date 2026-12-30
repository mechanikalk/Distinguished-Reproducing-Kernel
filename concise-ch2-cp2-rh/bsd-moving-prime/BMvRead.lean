import BMvCells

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

/-- A single constrained count fixes the signed output at every
    endpoint. This implication does not require a span test. -/
theorem bmv_from (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (trace : ∀ a, BUCoeff Q e o A B h p a →
      ∃ c r d, BARead Q e o A B p F c r ∧ IntrinsicSum Q c i d ∧ IntrinsicSum Q d a p)
    (ph : am_mul Q e o p h g) (right : BORepeat Q e o (BUCoeff Q e o A B g) i H)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) :
    BMvRead Q e o A B p i F G n u ↔ BOTotal Q e o H n u := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  obtain ⟨a,pa,ha,_,out,rel⟩ := bmv_filter w hA hB mask path hp keep ph right
  obtain ⟨c,r,d,read,ci,da⟩ := trace a pa
  have grp := an_group w
  constructor
  · rintro ⟨c₁,r₁,d₁,b,x,y,z,also,ci',db,orig,f1,f2,⟨l,v,s,pz,by',xl,uv⟩⟩
    have dd := grp.single ((ag_rows w (ba_single w read also).1 am_refl am_refl).mp ci) ci'
    have ab := grp.cancel ((ag_rows w dd am_refl am_refl).mp da) db am_refl
    obtain ⟨t,obs⟩ := (bo_sum_data w (bo_sum_data w out)).1 n hn nn
    obtain ⟨_,_,_,pz',ay,xl',tv⟩ := be_total w data out hp.1 hp.2.1 ha rel hn nn orig f1 f2 obs
    have ss := grp.single ((ag_rows w am_refl (am_congr w pz' pz am_refl am_refl) am_refl).mp xl') xl
    have tu := grp.cancel (an_swap w ((ag_rows w am_refl (am_congr w ay by' ab am_refl) ss).mp tv))
      (an_swap w uv) am_refl
    exact bsm_end w obs tu
  · intro obs
    have stride := bk_stride w data hp.1 hp.2.1
    obtain ⟨x,orig⟩ := bo_exists w (bo_sum_data w data) (rc_null am_refl) hn
    obtain ⟨y,f1⟩ := bo_exists w (bo_sum_data w stride) (rc_null am_refl) hn
    obtain ⟨z,f2⟩ := bo_exists w (bo_sum_data w (bk_stride w stride hp.1 hp.2.1)) (rc_null am_refl) hn
    exact ⟨c,r,d,a,x,y,z,read,ci,da,orig,f1,f2,
      be_total w data out hp.1 hp.2.1 ha rel hn nn orig f1 f2 obs⟩

/-- Recover the entire corrected total from the surviving cells and
    two strides of the original scan. The very same step witnesses
    constrain the cell count and the depth of that scan. -/
theorem bmv_read (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (steps : BPySteps Q e o A B h p i C F G)
    (ph : am_mul Q e o p h g) (right : BORepeat Q e o (BUCoeff Q e o A B g) i H)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) :
    BMvRead Q e o A B p i F G n u ↔ BOTotal Q e o H n u := by
  have path := (bpy_chain w hA hB mask nh steps).2
  exact bmv_from w hA hB mask hp keep path
    (fun _ pa => bmv_trace w hA hB mask hp keep steps pa) ph right hn nn

#print axioms bmv_from
#print axioms bmv_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
