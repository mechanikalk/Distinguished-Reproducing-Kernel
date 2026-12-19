import HMKeep
import HMNeedle

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f i q t : X} {K L : X → X → X → Prop}
variable {α β : Type} {I : α → Prop} {J : β → Prop}
variable {F : (α → X → Prop) → X → Prop} {G : (β → X → Prop) → X → Prop}
variable {H : (((X → X → X) × α × β) → X → Prop) → X → Prop}
variable {S₀ : ((X → X → X) × α × β) → Prop}
variable {A : X → X → (α → X) → (α → X) → Prop}
variable {φ : α → X} {ι ν : α} {κ : β}
variable {W : X → X → X → (X → X → X → Prop) → Prop}

/-- A unit state in the observed space. Pairing any valid state with
    it reads that state's weighted input at the midpoint against e. -/
def HMProbe (Q : X → X → Prop) (e o : X) {α : Type} (I : α → Prop)
    (F : (α → X → Prop) → X → Prop) (R : (α → X) → (α → X) → Prop)
    (ν : α) (U : (X × (α → X)) × (X × (α → X))) : Prop :=
  HOSpace Q e o F R U ∧
    (∀ (Y : (X × (α → X)) × (X × (α → X))) x t, HTValid Q e Y →
      am_mul Q e o Y.1.1 (Y.1.2 ν) x → HTPair Q e o F Y U t → ap_value Q e o x e t) ∧
    HTPair Q e o F U U e ∧
    (∀ j, I j → ∀ x, am_mul Q e o U.1.1 (U.1.2 j) x → Aligned Q e x) ∧
    (∀ j, I j → ∀ x, am_mul Q e o U.2.1 (U.2.2 j) x → Aligned Q e x)

/-- Retain the scalar entries and the unit value at the marked position
    alongside the reading against every weighted table. -/
def HMSeed (Q : X → X → Prop) (e o : X) {α : Type}
    (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ι : α) : Prop :=
  ∃ φ : α → X, SameRow Q (φ ι) e ∧ HKAxis Q e I φ ∧ ∀ (B : X × (α → X)) x t,
    am_mul Q e o B.1 (B.2 ι) x → HTRead Q e o F B (e,φ) t → ap_value Q e o x e t

theorem hm_blank (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    {B : X × (α → X)} (read : HTRead Q e o F B (e,fun _ => o) t) : SameRow Q t o := by
  obtain ⟨_,back⟩ := ht_read_total (A:=(e,fun _ : α => o)) (B:=B) w idx am_unit
    (hk_weights w read).1
  exact (aq_star_zero w (ht_read_star w idx back read)).mpr
    (ht_blank (φ:=fun _ => o) w idx (fun _ _ => am_refl) back)

theorem hm_seed_cell (w : rw_marked Q e o f M D P) :
    HMSeed Q e o (fun j => False ∨ j = e) (HKOne Q e o) e :=
  ⟨fun _ => e,am_refl,fun _ _ => am_unit,fun _ _ _ bx read => hk_dual_entry w read bx⟩

/-- Extending the segment leaves its initial reading unchanged. -/
theorem hm_seed_join (w : rw_marked Q e o f M D P) (idx : IndexSum Q o J G)
    (cover : HKCover I J ι κ S₀) (split : HKSplit Q ι κ F G H)
    (seed : HMSeed Q e o I F ι) : HMSeed Q e o S₀ H (HKLeft κ ι) := by
  obtain ⟨φ,head,axis,test⟩ := seed
  refine ⟨HKPut φ (fun _ => o),head,(hk_axis cover).mpr ⟨axis,fun _ _ => am_null w⟩,?_⟩
  intro B x t bx read
  obtain ⟨a,_,left,right,ab⟩ := hk_dual_split w split read
  have pair := test (B.1,fun j => B.2 (HKLeft κ j)) x a bx left
  exact ap_compat w pair am_refl am_refl ((rc_add_zero w (hm_blank w idx right)).mp ab)

/-- A blank at the outer start admits the input. A blank weight in
    the response slot keeps the midpoint reading and the unit norm. -/
theorem hm_make_probe (w : rw_marked Q e o f M D P) (ready : HKReady Q e o I F ι A)
    (head : SameRow Q (φ ν) e) (blank : SameRow Q (φ ι) o) (axis : HKAxis Q e I φ)
    (measure : ∀ (B : X × (α → X)) x t, am_mul Q e o B.1 (B.2 ν) x →
      HTRead Q e o F B (e,φ) t → ap_value Q e o x e t) :
    ∃ U, HMProbe Q e o I F (A o o) ν U := by
  let U : (X × (α → X)) × (X × (α → X)) := ((e,φ),(o,fun _ => o))
  obtain ⟨idx,_,first,fill,spike,_⟩ := ready
  have seen : HOSpace Q e o F (A o o) U := by
    refine ⟨(hk_input (Z:=U.1) w idx first spike fill).mpr
      (am_move w am_one_left am_refl am_refl blank),am_null w,?_⟩
    exact fun _ _ _ _ read => ht_read_zero w read (.inr am_refl)
  have test : ∀ (Y : (X × (α → X)) × (X × (α → X))) x t, HTValid Q e Y →
      am_mul Q e o Y.1.1 (Y.1.2 ν) x → HTPair Q e o F Y U t → ap_value Q e o x e t := by
    rintro Y x t _ yx ⟨a,b,left,right,ab⟩
    exact ap_compat w (measure Y.1 x a yx left) am_refl am_refl
      ((rc_add_zero w (ht_read_zero w right (.inr am_refl))).mp ab)
  have valid := ho_valid seen
  obtain ⟨t,read⟩ := ht_pair_total w idx valid valid
  have ee := test U e t valid (am_move w am_one_left am_refl am_refl head) read
  obtain ⟨a,b,left,right,ab⟩ := read
  exact ⟨U,seen,test,⟨a,b,left,right,
    (ag_rows w am_refl am_refl (ap_unique w ee (ap_scalar w am_unit))).mp ab⟩,
    fun j hj _ mul => am_closed w mul (axis j hj),fun _ _ _ mul => am_closed w mul (am_null w)⟩

/-- The first position of the second copy is exactly the join.
    The first copy contributes only a blank to this reading. -/
theorem hm_probe (w : rw_marked Q e o f M D P)
    {S₀ : ((X → X → X) × α × α) → Prop}
    {H : (((X → X → X) × α × α) → X → Prop) → X → Prop}
    (ready : HKReady Q e o I F ι A) (seed : HMSeed Q e o I F ι)
    (sum : IndexSum Q o S₀ H) (cover : HKCover I I ι ι S₀) (split : HKSplit Q ι ι F F H) :
    ∃ U, HMProbe Q e o S₀ H (HKJoin ι ι A A o o) (HKRight ι ι) U := by
  obtain ⟨φ,head,axis,test⟩ := seed
  have both := hk_ready_join w ready ready sum cover split
  refine hm_make_probe (φ:=HKPut (fun _ => o) φ) w both head am_refl
    ((hk_axis cover).mpr ⟨fun _ _ => am_null w,axis⟩) ?_
  intro B x t bx read
  obtain ⟨_,b,left,right,ab⟩ := hk_dual_split w split read
  have pair := test (B.1,fun j => B.2 (HKRight ι j)) x b bx right
  exact ap_compat w pair am_refl am_refl
    ((rc_add_zero w (hm_blank w ready.1 left)).mp (an_swap w ab))

/-- Carry the unit test through the same assembly that recovers
    the weak forms for every displacement. -/
theorem hm_segment (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (word : HKWord Q e o K L i q W) :
    ∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ι : α)
      (A : X → X → (α → X) → (α → X) → Prop),
      HKReady Q e o I F ι A ∧ HMSeed Q e o I F ι ∧ HMNeedle Q e o I F ι ∧ HMKeep Q e o I A ∧
      ∀ d z, am_mul Q e o d d z → HKFit Q e o K L d I F A (W d) := by
  refine word (fun _ T => ∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
    (ι : α) (A : X → X → (α → X) → (α → X) → Prop),
    HKReady Q e o I F ι A ∧ HMSeed Q e o I F ι ∧ HMNeedle Q e o I F ι ∧ HMKeep Q e o I A ∧
    ∀ d z, am_mul Q e o d d z → HKFit Q e o K L d I F A (T d)) ?_ ?_
  · intro p b _ pe
    exact ⟨X,_,_,e,HKCell Q e o p,hk_ready_cell w (ad_axis w pe),hm_seed_cell w,
      hm_needle_cell w,hm_keep_cell w (ad_axis w pe),
      fun _ _ dd => hk_cell_fit w k' l' dd (ad_axis w pe)⟩
  rintro a T p b ⟨α,I,F,ι,A,ready,seed,needle,keep,all⟩ _ pa
  have base := hk_ready_cell w (ad_axis w pa)
  obtain ⟨S,H,sum,cover,split⟩ := hk_index w ready.1 base.1 ready.2.1 base.2.1
  refine ⟨_,S,H,HKLeft e ι,HKJoin ι e A (HKCell Q e o p),
    hk_ready_join w ready base sum cover split,hm_seed_join w base.1 cover split seed,
    hm_needle_join w ready.1 base.1 cover split needle (hm_needle_cell w),
    hm_keep_join w cover (hk_cell_head w) base.2.1 keep (hm_keep_cell w (ad_axis w pa)),?_⟩
  intro d z dd
  exact hk_append w cover split base.2.1 (hk_cell_head w) (all d z dd)
    (hk_cell_fit w k' l' dd (ad_axis w pa))

/-- The graph, its observed action and its unit midpoint probe are
    supplied together before any displacement is tested. -/
theorem hm_family (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (word : HKWord Q e o K L i q W) :
    ∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ι ν : α)
      (A : X → X → (α → X) → (α → X) → Prop),
      HKFamily Q e o K L W I F ι ν A ∧ HKLaw Q e o I F (A o o) ∧
      HMNeedle Q e o I F ι ∧ HMKeep Q e o I A ∧
      ∃ U, HMProbe Q e o I F (A o o) ν U := by
  obtain ⟨α,I,F,j,A,ready,seed,needle,keep,fit⟩ := hm_segment w k' l' word
  obtain ⟨S,H,sum,cover,split⟩ := hk_index w ready.1 ready.1 ready.2.1 ready.2.1
  have both := hk_ready_join w ready ready sum cover split
  refine ⟨_,S,H,HKLeft j j,HKRight j j,HKJoin j j A A,
    ⟨both,(cover _).mpr (.inr ⟨j,ready.2.1,rfl⟩),?_,
      fun _ _ dd => hk_twin w ready cover split (fit _ _ dd)⟩,
    hk_law w both,hm_needle_join w ready.1 ready.1 cover split needle needle,
    hm_keep_join w cover ready.2.2.1 ready.2.1 keep keep,hm_probe w ready seed sum cover split⟩
  have test : ∀ x y : (X → X → X) × α × α, x = y → SameRow Q (x.1 e o) (y.1 e o) := by
    intro x y eq
    cases eq
    exact am_refl
  exact fun eq => am_one_live w (test _ _ eq)

#print axioms HMProbe
#print axioms HMSeed
#print axioms hm_blank
#print axioms hm_seed_cell
#print axioms hm_seed_join
#print axioms hm_make_probe
#print axioms hm_probe
#print axioms hm_segment
#print axioms hm_family
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
