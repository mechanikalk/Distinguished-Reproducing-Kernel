import BSimFactor
import BSimPair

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

/-- Record a single position and its two signs throughout [b,l].
    The divisors of d c + u are the actual primes of observation.
    At each such prime retain both cell indices and the original
    losses, between the same two successive signed layers. -/
def BSimRange (Q : X → X → Prop) (e o A B h : X) (F G : X → X → Prop)
    (b l t s x y z : X) : Prop :=
  (∀ p, CountPrime Q e o p → Within Q e o p t → BPoAt Q e o p p x) ∧
    ∃ d u, BUPoint Q e o A B x y ∧ BUPoint Q e o A B x z ∧ IntrinsicSum Q y z o ∧
      rc_count Q e o d ∧ ¬ SameRow Q d o ∧ rc_count Q e o u ∧
      CountCoprime Q e o u d ∧ am_mul Q e o d y u ∧
    ∀ c, rc_count Q e o c → ¬ SameRow Q c o →
      Within Q e o b c → Within Q e o c l →
      ∃ v m, am_mul Q e o d c v ∧ IntrinsicSum Q v u m ∧
      (∃ p, CountPrime Q e o p ∧ CountDvd Q e o p m) ∧
      ∀ p, CountPrime Q e o p →
        (CountDvd Q e o p m ↔ BVAt Q e o p z c) ∧
        (CountDvd Q e o p m →
         ¬ Within Q e o p t ∧ Within Q e o p s ∧
         (∀ a, rc_count Q e o a → Within Q e o a l → BVAt Q e o p z a → SameRow Q a c) ∧
         (∃ a r n m₁ i₁ j₁, Smaller Q e o l r ∧ IntrinsicSum Q c r p ∧
          IntrinsicSum Q n e i₁ ∧ IntrinsicSum Q m₁ e j₁ ∧
          BVCell Q e o p x z i₁ ∧ BVCell Q e o p x y j₁ ∧ ¬ SameRow Q i₁ j₁ ∧
          BOrLoss Q e o A B h F G c p a n ∧ BOrLoss Q e o A B h F G r p a m₁))

/-- No choice of a prime at one c can interfere with the other
    ordinates in this interval. Every prime factor works and can
    serve at most one ordinate. -/
theorem bsim_range (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (data : BOData Q e o G) (unit : G e e)
    (hl : rc_count Q e o l)
    (late : ∀ c, Within Q e o b c → ¬ SameRow Q c e)
    (ll : IntrinsicSum Q l l j)
    (cols : ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p k →
      ¬ Within Q e o p t ∧ ¬ Within Q e o p j ∧ BSpColumn Q e o A B h i F G p ∧
      ∀ c, rc_count Q e o c → ¬ SameRow Q c o →
      Within Q e o b c → Within Q e o c l → ∀ a y, F a y → ¬ BVAt Q e o p y c ∧
        ∀ z, IntrinsicSum Q y z o → ¬ BVAt Q e o p z c)
    (poles : ∀ p, CountPrime Q e o p → CountDvd Q e o p k → BPoAt Q e o p p x)
    (small : ∀ p, CountPrime Q e o p → Within Q e o p t → BPoAt Q e o p p x) (live : BULive Q e o A B x) :
    ∃ s y z, rc_count Q e o s ∧ BSimRange Q e o A B h F G b l t s x y z := by
  obtain ⟨y,z,d,u,point,other,neg,hd,nd,hu,cop,dy⟩ := bsim_fraction w live
  obtain ⟨L,hL,dl⟩ := cd_mul w hd hl
  obtain ⟨s,Lu⟩ := (an_group w).reversible.toProbeSum.total L u
  refine ⟨s,y,z,count_add w hL hu Lu,small,d,u,point,other,neg,hd,nd,hu,cop,dy,?_⟩
  intro c hc nc bc cl
  obtain ⟨v,hv,dc⟩ := cd_mul w hd hc
  obtain ⟨m,vu⟩ := (an_group w).reversible.toProbeSum.total v u
  have hm := count_add w hv hu vu
  have nm : ¬ SameRow Q m o := fun mo => aq_live w dc nd nc
    (ro_proper w (roc_nonnegative w hv) (roc_nonnegative w hu)
      ((ag_rows w am_refl am_refl mo).mp vu)).1
  have cv := divisor_within w hc (aq_live w dc nd nc)
    ⟨d,hd,aq_comm w dc (cd_axis w hc)⟩
  have ne := late m (within_trans w (within_trans w bc cv) ⟨u,hu,vu⟩)
  refine ⟨v,m,dc,vu,count_prime_factor w hm nm ne,?_⟩
  intro p hp
  obtain ⟨exactly,atP⟩ := bsim_factor w hA hB poles point neg hd hu cop dy hc dc vu hp
  refine ⟨exactly,?_⟩
  intro pm
  obtain ⟨pk,a,ha,ap,xa⟩ := atP pm
  obtain ⟨pt,pj,col,miss⟩ := cols p hp pk
  have ms := bds_harmonic_add w (be_mono w hd cl dc dl) (bo_inside w) vu Lu
  have zc := exactly.mp pm
  refine ⟨pt,within_trans w (divisor_within w hp.1 nm pm) ms,?_,
    bsim_cells w hA hB data unit hp col hl ll pj hc nc cl (miss c hc nc bc cl)
      point other neg zc ha ap xa⟩
  intro r hr rl zr
  have above : ∀ a, rc_count Q e o a → Within Q e o a l → Smaller Q e o a p :=
    fun a ha al => (bds_bound w (.inl hp.1) ha).resolve_right (fun pa =>
      pj (within_trans w (within_trans w pa al) ⟨l,hl,ll⟩))
  exact bv_unique w hp hr hc (above r hr rl) (above c hc cl) zr zc

#print axioms BSimRange
#print axioms bsim_range
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
