import BAInterval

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- At every prescribed level, all sufficiently long prefixes have
    at least that much negative weight. Each division is cleared at
    a common multiple supplied for the particular endpoint. -/
def BAUnbounded (Q : X → X → Prop) (e o : X) (F : X → X → Prop) : Prop :=
  ∀ k, rc_count Q e o k → ∃ b, rc_count Q e o b ∧
    ∀ n, rc_count Q e o n → Within Q e o b n →
      (∃ l, rc_count Q e o l ∧ ¬ SameRow Q l o ∧ BACovers Q e o n l) ∧
      ∀ l, rc_count Q e o l → ¬ SameRow Q l o → BACovers Q e o n l →
        (∃ v, BOScan Q e o (BACharge Q e o F l) o n v) ∧
        ∀ u v, am_mul Q e o k l u → BOScan Q e o (BACharge Q e o F l) o n v →
          Within Q e o u v

theorem ba_stack (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m)
    (blocks : ∀ b, rc_count Q e o b → ¬ SameRow Q b o →
      ∃ n, BAInterval Q e o (BUCoeff Q e o A B h) m b n)
    (hk : rc_count Q e o k) :
    ∃ n, rc_count Q e o n ∧ ¬ SameRow Q n o ∧
      ∀ l v x y, rc_count Q e o l → BOScan Q e o (BACharge Q e o (BUCoeff Q e o A B h) l) o n v →
        am_mul Q e o k l x → am_mul Q e o m v y → Within Q e o x y := by
  let F' := BUCoeff Q e o A B h
  refine rc_induct hk (fun j => ∃ n, rc_count Q e o n ∧ ¬ SameRow Q n o ∧
    ∀ l v x y, rc_count Q e o l → BOScan Q e o (BACharge Q e o F' l) o n v →
      am_mul Q e o j l x → am_mul Q e o m v y → Within Q e o x y) ?_ ?_
  · intro j jo
    refine ⟨e,count_one w,am_one_live w,?_⟩
    intro l v x y _ scan jl mv
    exact ⟨y,count_mul w hm (ba_count w scan) mv,
      an_swap w ((rc_add_zero w ((am_zero w jl).mpr (.inl jo))).mpr am_refl)⟩
  rintro i j hi ⟨b,hb,nb,ih⟩ ij
  obtain ⟨n,hn,⟨d,hd,_,bd⟩,step⟩ := blocks b hb nb
  have nz : ¬ SameRow Q n o := fun no => nb (ro_proper w (roc_nonnegative w hb)
    (roc_nonnegative w hd) ((ag_rows w am_refl am_refl no).mp bd)).1
  refine ⟨n,hn,nz,?_⟩
  intro l v x y hl scan jl mv
  obtain ⟨a,r,c,old,_,ar,mr,lc⟩ := step l v hl scan
  obtain ⟨p,_,il⟩ := cd_mul w hi hl
  obtain ⟨q,_,ma⟩ := cd_mul w hm (ba_count w old)
  obtain ⟨s,hs,ps⟩ := ih l a p q hl old il ma
  obtain ⟨t,ht,lt'⟩ := lc
  obtain ⟨z,st⟩ := (an_group w).reversible.toProbeSum.total s t
  exact ⟨z,count_add w hs ht st,bp_grid w ps lt' (ag_distrib w ar ma mr mv)
    (ad_right w (an_group w) ij il am_one_left jl) st⟩

theorem ba_unbounded (w : rw_marked Q e o f M D P)
    (data : BOData Q e o (BUCoeff Q e o A B h))
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (blocks : ∀ b, rc_count Q e o b → ¬ SameRow Q b o →
      ∃ n, BAInterval Q e o (BUCoeff Q e o A B h) m b n) :
    BAUnbounded Q e o (BUCoeff Q e o A B h) := by
  intro k hk
  obtain ⟨j,hj,mk⟩ := cd_mul w hm hk
  obtain ⟨b,hb,_,lower⟩ := ba_stack w hm blocks hj
  refine ⟨b,hb,?_⟩
  intro n hn bn
  refine ⟨count_common_multiple w hn,?_⟩
  intro l hl _ cover
  refine ⟨ba_supply w data hn hl cover,?_⟩
  intro u v kl scan
  obtain ⟨a,old,av⟩ := ba_prefix w hb bn scan
  obtain ⟨x,_,jl⟩ := cd_mul w hj hl
  obtain ⟨y,_,ma⟩ := cd_mul w hm (ba_count w old)
  exact within_trans w (be_order w hm nm (count_mul w hk hl kl) (ba_count w old)
    (bhc_assoc w mk kl jl) ma (lower l a x y hl old jl ma)) av

#print axioms BAUnbounded
#print axioms ba_stack
#print axioms ba_unbounded
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
