import BIRank
import BIOrder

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


variable {α : Type} {I : α → Prop} {F : (α → X → Prop) → X → Prop}
variable {ι : α} {A B : X → X → (α → X) → (α → X) → Prop}
variable {C : X → X → X → X → X → X → X → X → X → X → Prop}
variable {W : X → X → X → (X → X → X → Prop) → Prop}
variable {J : ((X → X → X) × α × α) → Prop}
variable {H : (((X → X → X) × α × α) → X → Prop) → X → Prop}
variable {N : (X × (((X → X → X) × α × α) → X)) × (X × (((X → X → X) × α × α) → X))}

/-- Compare tests on one fixed realization. The quantification over
    the readings of cells is independent of the comparison at a square. -/
def BIBalance (Q : X → X → Prop) (e o i : X) (K L : X → X → X → Prop)
    (C : X → X → X → X → X → X → X → X → X → X → Prop) {α : Type}
    (F : (α → X → Prop) → X → Prop) (R : (α → X) → (α → X) → Prop)
    (N : (X × (α → X)) × (X × (α → X))) : Prop :=
  (∀ h d z, Aligned Q e h → am_mul Q e o i h d → am_mul Q e o d d z →
    (BSDOrderOne Q o C z ↔ BSDRankOne Q e o F R N h) ∧
    (BIOrderTwo Q e o C z ↔ BIRankTwo Q e o i z F R N) ∧
    ((∃ m, BIArea Q e o C z m ∧ ¬ SameRow Q m o) ↔
      ¬ ∃ U V, BISigned Q e o i z F R N U V) ∧
    ((∃ m, BIArea Q e o C z m ∧ ¬ SameRow Q m o) ∨ BIOrderTwo Q e o C z)) ∧
  ∀ x y u v r s a b h g U V Y Z t,
    ap_value Q e o x y a → ap_value Q e o u v b →
    IntrinsicSum Q x x r → IntrinsicSum Q u u s →
    Aligned Q e h → am_mul Q e o i h a → Aligned Q e g → am_mul Q e o i g b →
    HMEigen Q e o F R (HMCore Q e o F R N) h U V →
    HMEigen Q e o F R (HMCore Q e o F R N) g Y Z →
    HTPair Q e o F U Y t → BSDHidden Q K L x y → BSDHidden Q K L u v →
      SameCell K L x y u v ∧ (SameCell K L r y s v ↔ ¬ SameRow Q t o) ∧
        (¬ SameCell K L r y s v ↔ SameRow Q t o)

theorem bi_balance (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (seq : HVSequence Q e o i q C) (twin : HQTwin Q e o I F ι A J H N)
    (balance : BSDBalance Q e o i q C I F ι A H N) :
    BIBalance Q e o i K L C H (HKJoin ι ι A A o o) N := by
  have idx := twin.1
  have seed := twin.2.2.2.1
  refine ⟨?_,fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => bi_hidden_read w kc lc hi idx seed⟩
  intro h d z rh ih dd
  have rz := am_closed w dd (ad_axis w dd)
  obtain ⟨ord,⟨m,meas,uniq⟩,law⟩ := bi_law w hi kc lc seq z rz
  obtain ⟨rank,absent,cases',_⟩ := balance h d z rh ih dd
  have fromState : (∃ U V, BISigned Q e o i z H (HKJoin ι ι A A o o) N U V) →
      BSDOrderOne Q o C z := by
    rintro ⟨_,_,k,a,rk,ik,aa,ev⟩
    exact (balance k a z rk ik aa).1.mpr ((bsd_minor w idx seed).mpr ⟨_,_,ev⟩)
  have live : (∃ m, BIArea Q e o C z m ∧ ¬ SameRow Q m o) ↔
      (∃ c t, HVAt Q C z z c t ∧ ¬ SameRow Q c o) := by
    constructor
    · rintro ⟨r,ar,nr⟩
      obtain ⟨c,t,val⟩ := hv_values w seq rz rz
      obtain ⟨_,_,_,_,_,_,_,actual,test,_⟩ := law c t val
      exact ⟨c,t,val,fun co => nr (am_trans ((uniq r).mp ar)
        (am_trans (am_rev ((uniq _).mp actual)) (test.mpr co)))⟩
    rintro ⟨c,t,val,nc⟩
    obtain ⟨_,_,y,_,_,_,_,actual,test,_⟩ := law c t val
    exact ⟨y,actual,fun yo => nc (test.mp yo)⟩
  refine ⟨rank,⟨?_,?_⟩,⟨?_,?_⟩,cases'.imp live.mpr ord.mp⟩
  · intro second
    have root := ord.mpr second
    have nz : ¬ SameRow Q z o := by
      intro zo
      obtain ⟨_,val,_⟩ := root
      have pos : ro_real_square Q e o z :=
        ⟨o,am_star_zero,am_move w (am_zero_right w (am_null w)) am_refl am_refl (am_rev zo)⟩
      exact (bsd_positive w pos (hv_at seq val)).2 am_refl
    exact bi_rank w hi idx seed rh ih dd nz (fun k a rk ik aa =>
      (bsd_minor w idx seed).mp ((balance k a z rk ik aa).1.mp root))
  · rintro ⟨U,V,_,_,_,_,_,_,_,ev,_⟩
    exact ord.mp (fromState ⟨U,V,ev⟩)
  · intro nonzero ev
    exact absent.mp (live.mp nonzero) ((bsd_minor w idx seed).mp (rank.mp (fromState ev)))
  intro none
  apply live.mpr
  apply absent.mpr
  rintro ⟨U,V,ev⟩
  exact none ⟨U,V,h,d,rh,ih,dd,ev⟩

#print axioms BIBalance
#print axioms bi_balance
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
