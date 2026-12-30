import BPfHitScan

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
variable {E₀ : X → Prop}

/-- The count changes exactly when the only possible new prime
    divisor is both new to m and outside the prescribed exclusion. -/
theorem bpf_only (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (hp : CountPrime Q e o p)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (nn : ¬ SameRow Q n o)
    (mn : CountDvd Q e o m n) (pn : CountDvd Q e o p n)
    (only : ∀ j, CountPrime Q e o j → CountDvd Q e o j n →
      ¬ CountDvd Q e o j m → SameRow Q p j)
    (a : BODiv Q e o (BPgUnit Q e o t) m x) (b : BODiv Q e o (BPgUnit Q e o t) n y) :
    (¬ CountDvd Q e o p t → ¬ CountDvd Q e o p m → IntrinsicSum Q x e y) ∧
    ((CountDvd Q e o p t ∨ CountDvd Q e o p m) → SameRow Q x y) := by
  obtain ⟨u,scan,gain,flat⟩ := bpf_scan w hp hm mn pn only b
  have xu := bpf_pad w (bpg_unit w ht) hm nm (divisor_within w hm nn mn) a scan
  refine ⟨fun pt pm => (ag_rows w xu am_refl am_refl).mpr
    (gain ⟨pt,pm,divisor_within w hp.1 nn pn⟩),?_⟩
  exact fun skip => am_trans xu (flat (fun hit => skip.elim hit.1 hit.2.1))

/-- Multiplication by a prime counts that prime at most once. -/
theorem bpf_hit (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (hp : CountPrime Q e o p)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (pm : am_mul Q e o p m n)
    (a : BODiv Q e o (BPgUnit Q e o t) m x) (b : BODiv Q e o (BPgUnit Q e o t) n y) :
    (¬ CountDvd Q e o p t → ¬ CountDvd Q e o p m → IntrinsicSum Q x e y) ∧
    ((CountDvd Q e o p t ∨ CountDvd Q e o p m) → SameRow Q x y) := by
  refine bpf_only w ht hp hm nm (aq_live w pm hp.2.1 nm)
    ⟨p,hp.1,aq_comm w pm (cd_axis w hm)⟩ ⟨m,hm,pm⟩ ?_ a b
  intro j hj jn miss
  obtain ⟨d,hd,jd⟩ := (count_euclid w hj hp.1 hm pm jn).resolve_right miss
  have de := (hp.2.2.2 j d hj.1 hd jd).resolve_left hj.2.2.1
  exact am_congr w jd (am_one_right w (cd_axis w hj.1)) am_refl de

/-- Taking the entire positive prime power makes the same single
    change, since the cofactor in a block excludes its prime. -/
theorem bpf_block (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (block : BXBlock Q e o p i r m n)
    (a : BODiv Q e o (BPgUnit Q e o t) m x) (b : BODiv Q e o (BPgUnit Q e o t) n y) :
    (¬ CountDvd Q e o p t → IntrinsicSum Q x e y) ∧
    (CountDvd Q e o p t → SameRow Q x y) := by
  obtain ⟨hr,_,_,_,nn,pr,_,_⟩ := bx_block_info w block
  obtain ⟨hp,_,pow,hm,pm,rm⟩ := block
  have nm := fun mo => pm (cd_zero w hp.1 mo)
  have mn : CountDvd Q e o m n := ⟨r,hr,aq_comm w rm (cd_axis w hm)⟩
  have pn := cd_trans w pr (show CountDvd Q e o r n from ⟨m,hm,rm⟩)
  have only : ∀ j, CountPrime Q e o j → CountDvd Q e o j n →
      ¬ CountDvd Q e o j m → SameRow Q p j := by
    intro j hj jn miss
    have jr := (count_euclid w hj hr hm rm jn).resolve_right miss
    exact (hs_row_cases w p j).resolve_right (fun ne =>
      (multiplicity_support w hj ((multiplicity_power w hp pow j).2 ne)).mp jr am_refl)
  obtain ⟨gain,flat⟩ := bpf_only w ht hp hm nm nn mn pn only a b
  exact ⟨fun pt => gain pt pm,fun pt => flat (.inl pt)⟩

#print axioms bpf_only
#print axioms bpf_hit
#print axioms bpf_block
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
