import ParticleTripodCarry
import ParticleTripodIndependent
import ParticleTripodLength
import ParticleTripodSum
import ParticleTripodSelect

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Every accepted starting section extends to a full orthogonal
    orbit. The two other sections also have their own displacement
    motions. The square lengths and sum use the same normalization. -/
theorem particle_tripod_orbit (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (neg : IntrinsicSum Q e g o) (ck : TableAction K R') (dk : TableAction K S') (cl : TableAction L R')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (xy : R' x y) (xz : S' x z)
    (unique : ∀ H' J' a b c, PowerSpace Q e o K r H' → PowerSpace Q e o K r J' →
      H' x a → H' y b → H' z c → J' x a → J' y b → J' z c → Equivalent H' J')
    (pd : PowerSpace Q e o K r D') (dx : D' x e) (dy : D' y e) (dz : D' z e)
    (six : IntrinsicSum Q t t s)
    (all : ∀ H' I', PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
      ∃ a, ColumnPair Q e o K r H' I' a)
    (read : ∀ H' a b, PowerSpace Q e o K r H' → ColumnPair Q e o K r H' D' a →
      CyclicMean Q e o t x y z H' b → am_mul Q e o s a b)
    (fix : SectionMove R' D' D')
    (select : ∀ H', CyclicAxis Q e o r t K x y z R' T' H' ↔
      PowerSpace Q e o K r H' ∧ ∃ c, PlaneFit Q e o H' (BlockTwo Q e o f) c e c o ∧
        ∃ C, am_star Q e o c C ∧ IntrinsicSum Q c C o ∧
          ∃ h, am_mul Q e o c C h ∧ am_mul Q e o r h e) :
    ∀ H', CyclicAxis Q e o r t K x y z R' T' H' →
    (∀ Z', ReverseReading K L Z' → (∀ x y, Z' x y → K x y e ∧ L x y e) → Z' e f →
      PartnerRead Q e o Z' H' (SectionScale Q e o g H')) ∧
    ∃ I' J', PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
      SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J' ∧
      Equivalent (SectionAdd Q H' (SectionAdd Q I' J')) (SectionScale Q e o t D') ∧
      (∃ V', SplitMotion Q K I' V') ∧ (∃ W', SplitMotion Q K J' W') ∧
      (∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
        (∀ x, SectionAdd Q (SectionScale Q e o a H')
          (SectionAdd Q (SectionScale Q e o b I') (SectionScale Q e o c J')) x o) →
        SameRow Q a o ∧ SameRow Q b o ∧ SameRow Q c o) ∧
      ColumnPair Q e o K r H' I' o ∧ ColumnPair Q e o K r I' J' o ∧
      ColumnPair Q e o K r J' H' o ∧ ColumnPair Q e o K r I' H' o ∧
      ColumnPair Q e o K r J' I' o ∧ ColumnPair Q e o K r H' J' o ∧
      ∃ l, am_mul Q e o r l e ∧ ¬ SameRow Q l o ∧
        ColumnPair Q e o K r H' H' l ∧ ColumnPair Q e o K r I' I' l ∧
        ColumnPair Q e o K r J' J' l := by
  intro H' axis
  obtain ⟨ph,c,fit,C,star,_⟩ := (select H').mp axis
  obtain ⟨_,unit,_,split,I',pi,ih,hi⟩ := axis
  have rt := an_sum_axis w (an_sum_axis w am_unit am_unit two) am_unit three
  obtain ⟨J',pj,ji,hj,sum⟩ := particle_tripod_sum w kc lp two three neg ck dk cl back xy xz
    unique pd dx dy dz ph pi unit (am_one_right w rt) rt ih
  obtain ⟨_,ij,jh,ih',ji',hj',l,rl,nl,hh,ii,jj⟩ :=
    particle_tripod_length w kc lp two three six all read pd fix ph unit pi pj ck ih ji hj sum hi
  have next := particle_tripod_carry w kc lp ck hj split
  have last := particle_tripod_carry w kc lp ck ji next
  refine ⟨?_,I',J',pi,pj,ih,ji,hj,sum,last,next,
    particle_tripod_independent w kc lp two three all ph pi pj hi ij jh ih' ji' hj' nl hh ii jj,
    hi,ij,jh,ih',ji',hj',l,rl,nl,hh,ii,jj⟩
  intro Z' rev cells pin
  exact (particle_tripod_split w kc lp two three four neg rev cells pin ph
    (am_star_axis w star) fit).mp split

#print axioms particle_tripod_orbit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
