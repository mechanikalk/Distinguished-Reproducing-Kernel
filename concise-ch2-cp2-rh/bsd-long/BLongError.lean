import BLongAfter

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

/-- The signed discrepancy of the actual long spacings at n=r²,
    using a=r-1, t=nr and a common clearing l. Its definition
    contains no estimates, chosen marks or divisibility test. -/
def BLongError (Q : X → X → Prop) (e o : X) (G : X → X → Prop)
    (a r n l t E : X) : Prop :=
  ∃ z y b c p x u v j,
    BOScan Q e o (BLAt Q e o (BLongAfter Q e o r) G n) o r z ∧
    BOTotal Q e o G a y ∧ BOTotal Q e o (BSpSlice Q e o G l) a b ∧
    IntrinsicSum Q l l c ∧ am_mul Q e o n l p ∧
    am_mul Q e o c z x ∧ am_mul Q e o p y u ∧ am_mul Q e o t b v ∧
    IntrinsicSum Q x u j ∧ IntrinsicSum Q v E j

/-- An actual discrepancy exists at every covered square. -/
theorem blong_error (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (ha : rc_count Q e o a) (ar : IntrinsicSum Q a e r)
    (rr : am_mul Q e o r r n) (nt : am_mul Q e o n r t)
    (hl : rc_count Q e o l) (cover : BACovers Q e o r l) :
    ∃ E, BLongError Q e o G a r n l t E := by
  have hr := rc_succ ha ar
  have hn := count_mul w hr hr rr
  have ht := count_mul w hn hr nt
  have plus := (an_group w).reversible.toProbeSum.total
  have sub : BACovers Q e o a l :=
    fun d hd nd da => cover d hd nd (within_trans w da ⟨e,count_one w,ar⟩)
  obtain ⟨z,tail⟩ := bo_exists w (bl_at_data w (blong_after w hr) data hn) (rc_null am_refl) hr
  obtain ⟨y,scan⟩ := bo_exists w (bo_sum_data w data) (rc_null am_refl) ha
  obtain ⟨b,mean⟩ := bcn_average_read w data ha sub
  obtain ⟨c,ll⟩ := plus l l
  obtain ⟨p,hp,nl⟩ := cd_mul w hn hl
  obtain ⟨x,cz,_⟩ := am_total w (cd_axis w (count_add w hl hl ll)) z
  obtain ⟨u,py',_⟩ := am_total w (cd_axis w hp) y
  obtain ⟨v,tb,_⟩ := am_total w (cd_axis w ht) b
  obtain ⟨j,xu⟩ := plus x u
  obtain ⟨E,vE⟩ := (an_group w).reversible.onto v j
  exact ⟨E,z,y,b,c,p,x,u,v,j,tail,scan,mean,ll,nl,cz,py',tb,xu,vE⟩

#print axioms BLongError
#print axioms blong_error
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
