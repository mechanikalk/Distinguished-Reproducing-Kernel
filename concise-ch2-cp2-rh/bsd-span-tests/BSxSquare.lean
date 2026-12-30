import BSxCap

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

/-- Transport the same partial sum when every input observation
    is preserved. This does not select new representatives. -/
theorem bsx_scan (sub : ∀ i u, F i u → G i u) (scan : BOScan Q e o F d n s) :
    BOScan Q e o G d n s := by
  refine scan (fun x a => BOScan Q e o G d x a) (fun _ _ xo ao => bo_start xo ao) ?_
  intro i j u v hi old ij step
  refine bo_next hi old ij ?_
  rcases step with ⟨hit,t,entry,ut⟩|miss
  · exact .inl ⟨hit,t,sub j t entry,ut⟩
  exact .inr miss

/-- Read the two nested strides in the actual omission as one
    observation at spacing p squared. -/
theorem bsx_square (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o) (pp : am_mul Q e o p p q)
    (obs : BKAt Q e o (BKStride Q e o G p) n p z) :
    BKAt Q e o G n q z :=
  bsx_scan (F:=BOScan Q e o (BKStride Q e o (BKStride Q e o G p) p) o)
    (G:=BOScan Q e o (BKStride Q e o G q) o) (fun _ _ ys =>
      bsx_scan (F:=BKStride Q e o (BKStride Q e o G p) p) (G:=BKStride Q e o G q)
        (fun _ _ hit => be_square_pair w hp np pp (fun _ _ v => v) hit) ys) obs

/-- Expose the change z in the original total at this n.
    Both stride readings use the original coefficient and layer. -/
theorem bsx_change (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (out : BOData Q e o H)
    (hp : CountPrime Q e o p) (ha : Whole Q e o a) (rel : BEFilter Q e o p a G H)
    (pp : am_mul Q e o p p q)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (orig : BOTotal Q e o G n x) (other : BOTotal Q e o H n y) (yz : IntrinsicSum Q y z x) :
    ∃ u v r s, BKAt Q e o G n p u ∧ BKAt Q e o G n q v ∧
      am_mul Q e o a u r ∧ am_mul Q e o p v s ∧ IntrinsicSum Q z s r := by
  have stride := bk_stride w data hp.1 hp.2.1
  obtain ⟨u,first⟩ := (bo_sum_data w (bo_sum_data w stride)).1 n hn nn
  obtain ⟨v,second⟩ :=
    (bo_sum_data w (bo_sum_data w (bk_stride w stride hp.1 hp.2.1))).1 n hn nn
  obtain ⟨s,r,_,pv,au,xs,yr⟩ :=
    be_total w data out hp.1 hp.2.1 ha rel hn nn orig first second other
  obtain ⟨t,zs⟩ := (an_group w).reversible.toProbeSum.total z s
  have tr := (an_group w).cancel (az_rotate w yz zs xs) yr am_refl
  exact ⟨u,v,r,s,first,bsx_square w hp.1 hp.2.1 pp second,au,pv,
    (ag_rows w am_refl am_refl tr).mp zs⟩

#print axioms bsx_scan
#print axioms bsx_square
#print axioms bsx_change
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
