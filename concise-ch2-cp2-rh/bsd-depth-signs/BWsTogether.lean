import BWsAcross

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

/-- One threshold for all earlier depths, one restriction per endpoint.
    Every retained prime contributes to the terminal negative charge.
    The earlier readings use the same restriction and clearing. -/
def BWsTogether (Q : X → X → Prop) (e o : X) (F : X → X → Prop)
    (i : X) (G : X → X → Prop) (t : X) : Prop :=
  ∀ s, rc_count Q e o s → ∃ b, rc_count Q e o b ∧
    ∀ n, rc_count Q e o n → Within Q e o b n →
      ∃ u, rc_count Q e o u ∧ ¬ SameRow Q u o ∧ CountDvd Q e o t u ∧
        (∀ p, CountPrime Q e o p → Within Q e o p n →
          (¬ CountDvd Q e o p u ↔ ¬ CountDvd Q e o p t ∧ BWsSeen Q e o G n p)) ∧
        (∃ l, rc_count Q e o l ∧ ¬ SameRow Q l o ∧ BACovers Q e o n l) ∧
        ∀ l, rc_count Q e o l → ¬ SameRow Q l o → BACovers Q e o n l →
          ∀ j H, BORepeat Q e o F j H → Within Q e o j i →
            (∃ x, BOScan Q e o (BACharge Q e o (BNpOnly Q e o (BSpRough Q e o u H)) l) o n x) ∧
            ∀ x z, BOScan Q e o (BACharge Q e o (BNpOnly Q e o (BSpRough Q e o u H)) l) o n x →
              am_mul Q e o s l z → Within Q e o z x

theorem bws_together (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (one : F e e) (path : BORepeat Q e o F i G)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (ik : IntrinsicSum Q i e k)
    (big : ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p t → Within Q e o k p)
    (mass : BAUnbounded Q e o (BNpOnly Q e o (BSpRough Q e o t G))) :
    BWsTogether Q e o F i G t := by
  obtain ⟨hi,src⟩ := bo_layer w data path
  have hk := rc_succ hi ik
  have nk := roc_live w hi ik
  intro s hs
  obtain ⟨a,ha,ks⟩ := cd_mul w hk hs
  obtain ⟨b,hb,late⟩ := mass a ha
  refine ⟨b,hb,?_⟩
  intro n hn bn
  obtain ⟨u,hu,nu,tu,keep⟩ := bws_keep w src ht nt hn
  obtain ⟨avail,all⟩ := late n hn bn
  refine ⟨u,hu,nu,tu,keep,avail,?_⟩
  rintro l hl nl cover j H early ⟨r,hr,jr⟩
  obtain ⟨⟨y,last⟩,high⟩ := all l hl nl cover
  refine ⟨ba_supply w (bnp_only w (bsp_rough_data w (bo_layer w data early).2 hu nu))
    hn hl cover,?_⟩
  intro x z first sl
  have hz := count_mul w hs hl sl
  have hx := ba_count w first
  have hj := (bo_layer w data early).1
  obtain ⟨d,jd⟩ := (an_group w).reversible.toProbeSum.total j e
  have hd := rc_succ hj jd
  have nd := roc_live w hj jd
  have dr := an_swap w (az_rotate w (an_swap w jr) jd ik)
  obtain ⟨c,_,kz⟩ := cd_mul w hk hz
  obtain ⟨v,_,dy⟩ := cd_mul w hd (ba_count w last)
  obtain ⟨p,_,kx⟩ := cd_mul w hk hx
  have low := high c y (am_compose w ks sl kz) last
  have yv := be_mono w (ba_count w last) (be_pos w hd nd)
    (am_one_right w (cd_axis w (ba_count w last))) (aq_comm w dy (cd_axis w (ba_count w last)))
  exact be_order w hk nk hz hx kz kx (within_trans w (within_trans w low yv)
    (bws_across w data one path early hr jr ht nt hu nu tu keep hk nk big hd dr hn hl nl cover
      first last kx dy))

#print axioms BWsTogether
#print axioms bws_together
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
