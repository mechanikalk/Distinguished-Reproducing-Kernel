import ParticleProbeDiagonal
import ParticleProbePhase
import ParticleProbeCollision
import ParticleProbeOuter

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

variable {A' B' C' D' E' U' V' W' : X → X → Prop}

variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- The gain, the position of the blank row and a unique
    factorization characterize the same live tables. Together with
    their common ratio a diagonal now determines all inputs. -/
theorem particle_probe_read (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (pf : PowerSpace Q e o K e F') (pg : PowerSpace Q e o K e G')
    (wf : AxisWeight Q e o K L o F') (wg : AxisWeight Q e o K L e G')
    (fx : F' x e) (gx : G' x e)
    (pa : PowerSpace Q e o K r A') (pb : PowerSpace Q e o K r B')
    (ff : SectionProduct Q e o F' F' A') (fg : SectionProduct Q e o F' G' B')
    (ph : SixthPair Q e o a b) (kr : TableAction K R')
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (apart : ¬ SameRow Q p l)
    (checked : ∀ Φ, Coupling Q e o t K Φ → (∃ x y z, Φ x y z ∧ ¬ SameRow Q z o) →
      ∀ q, (∀ y, ∃ C', SectionProduct Q e o F' (fun x z => Φ x y z) C' ∧
        CensusGain Q e o K R' S' C' q) ↔
        (SameRow Q q l ∧ ∀ y, Φ f y o) ∨ (SameRow Q q p ∧ ∀ y, Φ e y o)) :
    let probe := fun (Φ : X → X → X → Prop) (q : X) =>
      ∀ y, ∃ C', SectionProduct Q e o F' (fun x z => Φ x y z) C' ∧
        CensusGain Q e o K R' S' C' q
    let live := fun (Φ : X → X → X → Prop) => ∃ x y z, Φ x y z ∧ ¬ SameRow Q z o
    let one := fun (Φ : X → X → X → Prop) (D' : X → X → Prop) =>
      ∃ H', PowerSpace Q e o K r H' ∧ (∀ x, Equivalent (Φ x) (OuterReading Q e o D' H' x)) ∧
        ∀ J', PowerSpace Q e o K r J' →
          (∀ x, Equivalent (Φ x) (OuterReading Q e o D' J' x)) → Equivalent H' J'
    (∀ Φ, Coupling Q e o t K Φ → live Φ →
      (∀ q, probe Φ q ↔
        (SameRow Q q l ∧ ∀ y, Φ f y o) ∨ (SameRow Q q p ∧ ∀ y, Φ e y o)) ∧
      (probe Φ l ↔ one Φ F') ∧ (probe Φ p ↔ one Φ G') ∧
      (probe Φ l ↔ ∀ y, MotionGain Q e o R' (fun x z => Φ x y z) a) ∧
      (probe Φ p ↔ ∀ y, MotionGain Q e o R' (fun x z => Φ x y z) b) ∧
      (∀ q u, probe Φ q → probe Φ u → SameRow Q q u)) ∧
    (∀ Φ Ψ, Coupling Q e o t K Φ → Coupling Q e o t K Ψ → live Φ → live Ψ →
      (∀ x z, Φ x x z ↔ Ψ x x z) → ∀ q, probe Φ q → probe Ψ q →
        ∀ x, Equivalent (Φ x) (Ψ x)) ∧
    (∀ H', PowerSpace Q e o K r H' → (∃ y z, H' y z ∧ ¬ SameRow Q z o) →
      Coupling Q e o t K (OuterReading Q e o F' H') ∧ live (OuterReading Q e o F' H') ∧
      Coupling Q e o t K (OuterReading Q e o G' H') ∧ live (OuterReading Q e o G' H') ∧
      (∀ q, probe (OuterReading Q e o F' H') q ↔ SameRow Q q l) ∧
      (∀ q, probe (OuterReading Q e o G' H') q ↔ SameRow Q q p)) ∧
    ∃ Φ Ψ, Coupling Q e o t K Φ ∧ Coupling Q e o t K Ψ ∧ live Φ ∧ live Ψ ∧
      (∀ x z, Φ x x z ↔ Ψ x x z) ∧ Φ x x e ∧ Ψ x x e ∧
      Φ e x e ∧ ¬ Ψ e x e ∧ Ψ f x e ∧ ¬ Φ f x e ∧ probe Φ l ∧ probe Ψ p := by
  intro probe live one
  have frame := particle_primitive_basis w
  have fo := (first f o).mpr (ap_swap w frame.2.2.2 am_star_zero)
  have go := (second e o).mpr frame.2.2.2
  have separate : ¬ SameRow Q l p := fun same => apart (am_rev same)
  have both : ∀ Φ, Coupling Q e o t K Φ → live Φ → (∀ y, Φ e y o) → (∀ y, Φ f y o) → False := by
    rintro Φ c ⟨x,y,z,xz,nz⟩ blankE blankF
    obtain ⟨_,_,_,_,⟨a,b,⟨d,yd,id⟩,⟨h,yh,jh⟩,ab⟩⟩ :=
      (particle_coupling_expand w kc lp two three select first second c x y z).mp xz
    have ao := (am_zero w id).mpr (.inr (particle_section_single w kc two three (c.2.1 e) yd (blankE y)))
    have bo := (am_zero w jh).mpr (.inr (particle_section_single w kc two three (c.2.1 f) yh (blankF y)))
    exact nz (am_trans (am_rev ((rc_add_zero w bo).mp ab)) ao)
  have obtainRows : ∀ H', PowerSpace Q e o K r H' → (∃ y z, H' y z ∧ ¬ SameRow Q z o) →
      Coupling Q e o t K (OuterReading Q e o F' H') ∧ live (OuterReading Q e o F' H') ∧
      Coupling Q e o t K (OuterReading Q e o G' H') ∧ live (OuterReading Q e o G' H') ∧
      (∀ q, probe (OuterReading Q e o F' H') q ↔ SameRow Q q l) ∧
      (∀ q, probe (OuterReading Q e o G' H') q ↔ SameRow Q q p) := by
    intro H' power active
    obtain ⟨cf,lf,zeroF⟩ := particle_probe_outer w kc lp two three select pf fx power active
    obtain ⟨cg,lg,zeroG⟩ := particle_probe_outer w kc lp two three select pg gx power active
    refine ⟨cf,lf,cg,lg,?_,?_⟩
    · intro q
      refine (checked _ cf lf q).trans ⟨?_,fun ql => .inl ⟨ql,(zeroF f).mpr fo⟩⟩
      rintro (⟨ql,_⟩|⟨_,blank⟩)
      · exact ql
      exact False.elim (both _ cf lf blank ((zeroF f).mpr fo))
    intro q
    refine (checked _ cg lg q).trans ⟨?_,fun qp => .inr ⟨qp,(zeroG e).mpr go⟩⟩
    rintro (⟨_,blank⟩|⟨qp,_⟩)
    · exact False.elim (both _ cg lg ((zeroG e).mpr go) blank)
    exact qp
  refine ⟨?_,?_,obtainRows,?_⟩
  · intro Φ c active
    have read := checked Φ c active
    have low : probe Φ l ↔ ∀ y, Φ f y o := by
      refine (read l).trans ⟨?_,fun zero => .inl ⟨am_refl,zero⟩⟩
      rintro (⟨_,zero⟩|⟨lp,_⟩)
      · exact zero
      exact False.elim (separate lp)
    have high : probe Φ p ↔ ∀ y, Φ e y o := by
      refine (read p).trans ⟨?_,fun zero => .inr ⟨am_refl,zero⟩⟩
      rintro (⟨pl,_⟩|⟨_,zero⟩)
      · exact False.elim (apart pl)
      exact zero
    obtain ⟨pureF,pureG⟩ := particle_probe_pure w kc lp two three select first second pf pg wf wg c
    obtain ⟨fa,gb⟩ := particle_probe_phase w kc lp two three select first second pf pg wf wg ph kr fr gr c
    refine ⟨read,low.trans pureF,high.trans pureG,low.trans fa,high.trans gb,?_⟩
    intro q u cq cu
    rcases (read q).mp cq with ⟨ql,bf⟩|⟨qp,be⟩
    · rcases (read u).mp cu with ⟨ul,_⟩|⟨_,be⟩
      · exact am_trans ql (am_rev ul)
      exact False.elim (both _ c active be bf)
    rcases (read u).mp cu with ⟨_,bf⟩|⟨up,_⟩
    · exact False.elim (both _ c active be bf)
    exact am_trans qp (am_rev up)
  · intro Φ Ψ c d lΦ lΨ diag q cq dq
    apply particle_probe_diagonal w kc lp two three four select first second c d diag
    rcases (checked Φ c lΦ q).mp cq with ⟨ql,bf⟩|⟨qp,be⟩
    · rcases (checked Ψ d lΨ q).mp dq with ⟨_,cf⟩|⟨qp,_⟩
      · exact .inl ⟨bf,cf⟩
      exact False.elim (apart (am_trans (am_rev qp) ql))
    rcases (checked Ψ d lΨ q).mp dq with ⟨ql,_⟩|⟨_,ce⟩
    · exact False.elim (apart (am_trans (am_rev qp) ql))
    exact .inr ⟨be,ce⟩
  obtain ⟨diag,xx,yy,ex,ne,fy,nf⟩ :=
    particle_probe_collision w kc two three first second pf pg pa pb ff fg fx gx
  obtain ⟨cf,lf,_,_,left,_⟩ := obtainRows B' pb
    ⟨x,e,particle_line_unit_product w kc two three pb.1 fg fx gx,am_one_live w⟩
  obtain ⟨_,_,cg,lg,_,right⟩ := obtainRows A' pa
    ⟨x,e,particle_line_unit_product w kc two three pa.1 ff fx fx,am_one_live w⟩
  exact ⟨_,_,cf,cg,lf,lg,diag,xx,yy,ex,ne,fy,nf,(left l).mpr am_refl,(right p).mpr am_refl⟩

#print axioms particle_probe_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
