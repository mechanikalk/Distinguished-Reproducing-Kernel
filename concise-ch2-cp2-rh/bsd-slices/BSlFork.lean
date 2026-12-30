import BSlSeparate
import BSlFirst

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

/-- A fixed prime and its first nonzero power work at once for all
    prescribed exponents that do not involve this prime. -/
def BSlFork (Q : X → X → Prop) (e o : X) (F G : X → X → Prop) (i p b y : X) : Prop :=
  BSlFirst Q e o G p b y ∧ BSlActive Q e o F G i b y ∧
  ∀ d t a, rc_count Q e o d → ¬ SameRow Q d o → G d a → ¬ SameRow Q a o →
    rc_count Q e o t → ¬ SameRow Q t o → CountDvd Q e o d t → ¬ CountDvd Q e o p t →
      ∃ c u z, am_mul Q e o b d c ∧ am_mul Q e o b t u ∧ am_mul Q e o y a z ∧
        rc_count Q e o u ∧ ¬ SameRow Q u o ∧ CountDvd Q e o d u ∧ CountDvd Q e o c u ∧
        BSlSlice Q e o d u G d a ∧ BSlSlice Q e o c u G c z ∧
        BSlSeparate Q e o G d t p c u ∧ BSlActive Q e o F G i d a ∧ BSlActive Q e o F G i c z

theorem bsl_seed (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (da : G d a) (u : X) : BSlSlice Q e o d u G d a := by
  have de := am_one_right w (cd_axis w hd)
  exact .inl ⟨e,count_one w,de,.inr
    ⟨fun p hp pe pu => bsp_avoid_unit w u p hp pu pe,d,de,da⟩⟩

theorem bsl_fork (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (hp : CountPrime Q e o p)
    (first : BSlFirst Q e o G p b y) :
    BSlFork Q e o (BUCoeff Q e o A B h) G i p b y := by
  have hh := ((bu_mask w hA hB).2 h mask).1
  have data := (bo_layer w (bu_data w (bu_law w hA hB hh)) path).2
  have one := bk_unit w (bu_start am_refl am_refl) path
  have fac := bsp_factor w hA hB hh path
  obtain ⟨hb,nb,pb,free⟩ := bsl_prime w hp first
  refine ⟨first,bsl_active w hA hB mask path hb nb first.1 first.2.1,?_⟩
  intro d t a hd nd da na ht nt dt miss
  obtain ⟨c,hc,bd⟩ := cd_mul w hb hd
  obtain ⟨u,hu,bt⟩ := cd_mul w hb ht
  have nc := aq_live w bd nb nd
  obtain ⟨z,cz⟩ := data.1 c hc nc
  have clear : BSpAvoid Q e o b d :=
    fun q hq qd qb => free t miss q hq qb (cd_trans w qd dt)
  have ya := bsl_product w data one fac hb nb hd nd clear bd first.1 da cz
  have du := cd_trans w dt (show CountDvd Q e o t u from ⟨b,hb,aq_comm w bt (cd_axis w ht)⟩)
  have cu : CountDvd Q e o c u := by
    obtain ⟨m,hm,dm⟩ := dt
    exact ⟨m,hm,am_compose w bd dm bt⟩
  exact ⟨c,u,z,bd,bt,ya,hu,aq_live w bt nb nt,du,cu,bsl_seed w hd da u,bsl_seed w hc cz u,
    bsl_separate w hd ht dt hp miss hb pb (free t miss) bd bt,
    bsl_active w hA hB mask path hd nd da na,
    bsl_active w hA hB mask path hc nc cz (aq_live w ya first.2.1 na)⟩

theorem bsl_fresh (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    BVOutside Q e o (fun p => ∃ b y, BSlFork Q e o (BUCoeff Q e o A B h) G i p b y) := by
  refine bv_map (bsl_first w hA hB mask nh path) ?_
  rintro p hp ⟨b,y,first⟩
  exact ⟨b,y,bsl_fork w hA hB mask path hp first⟩

#print axioms BSlFork
#print axioms bsl_seed
#print axioms bsl_fork
#print axioms bsl_fresh
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
