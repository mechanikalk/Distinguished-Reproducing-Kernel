import BYdBase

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- The existing equation evaluates any completed scan, including
    scans in which the number removed differs from the depth. -/
theorem byd_read (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hp : CountPrime Q e o p)
    (read : BARead Q e o A B p F c r) (ci : IntrinsicSum Q c i d) (da : IntrinsicSum Q d a p)
    (ha : Whole Q e o a) (out : BOData Q e o H) (rel : BEFilter Q e o p a G H)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) :
    BMvRead Q e o A B p i F G n u ↔ BOTotal Q e o H n u := by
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


/-- There is an output, unique up to row agreement, before any estimate. -/
theorem byd_supply (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hp : CountPrime Q e o p) (hi : rc_count Q e o i)
    (read : BARead Q e o A B p F c r)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) :
    (∃ u, BMvRead Q e o A B p i F G n u) ∧
      ∀ u v, BMvRead Q e o A B p i F G n u → BMvRead Q e o A B p i F G n v → SameRow Q u v := by
  have grp := an_group w
  obtain ⟨d,ci⟩ := grp.reversible.toProbeSum.total c i
  obtain ⟨a,da⟩ := grp.reversible.onto d p
  have hc : rc_count Q e o c := by
    obtain ⟨_,_,scan⟩ := read
    exact (count_read_counts w scan).2.1
  obtain ⟨b,pd⟩ := grp.reversible.toProbeSum.total p d
  have ha := be_integer w (bq_box_diff w (be_self w hp.1)
    (be_self w (count_add w hc hi ci)) (an_swap w da) pd)
  obtain ⟨H,out,rel⟩ := be_square_supply w data hp.1 hp.2.1 ha
  have eq := fun u => byd_read (u:=u) w data hp read ci da ha out rel hn nn
  have totals := bo_sum_data w (bo_sum_data w out)
  obtain ⟨u,obs⟩ := totals.1 _ hn nn
  exact ⟨⟨u,(eq u).mpr obs⟩,fun _ _ l r => totals.2.2 _ _ _ _ hn nn am_refl
    ((eq _).mp l) ((eq _).mp r)⟩

#print axioms byd_read
#print axioms byd_supply
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
