import ParticleProbePure

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ : X → X → X → Prop}
variable {e o f a b r t : X}
variable {F' G' R' : X → X → Prop}

/-- A single gain on every slice is exactly the vanishing of the
    other frame row. At that axis the point and the slice would
    otherwise give two distinct gains on the same live reading. -/
theorem particle_probe_phase (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (pf : PowerSpace Q e o K e F') (pg : PowerSpace Q e o K e G')
    (wf : AxisWeight Q e o K L o F') (wg : AxisWeight Q e o K L e G')
    (ph : SixthPair Q e o a b) (kr : TableAction K R')
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (coupled : Coupling Q e o t K Φ) :
    ((∀ y, Φ f y o) ↔ ∀ y, MotionGain Q e o R' (fun x z => Φ x y z) a) ∧
    ((∀ y, Φ e y o) ↔ ∀ y, MotionGain Q e o R' (fun x z => Φ x y z) b) := by
  have forward (i : X) (D' H' : X → X → Prop) (gain : MotionGain Q e o R' D' i)
      (power : PowerSpace Q e o K r H')
      (agree : ∀ x, Equivalent (Φ x) (OuterReading Q e o D' H' x)) :
      ∀ y, MotionGain Q e o R' (fun x z => Φ x y z) i := by
    intro y x u c d xu xc ud
    obtain ⟨l,m,xl,hm,lm⟩ := (agree x y c).mp xc
    obtain ⟨p,q,up,hq,pq⟩ := (agree u y d).mp ud
    have qm := particle_section_single w kc two three power.1 hq hm
    exact particle_reassociate w (gain x u l p xu xl up) lm (am_move w pq am_refl qm am_refl)
  have blank (u i j : X) (D' : X → X → Prop) (pair : SixthPair Q e o i j)
      (label : ∀ x c, D' x c ↔ ap_value Q e o x u c) (gain : MotionGain Q e o R' D' i)
      (other : ∀ y, MotionGain Q e o R' (fun x z => Φ x y z) j) : ∀ y, Φ u y o := by
    obtain ⟨v,uv⟩ := kr.total u
    obtain ⟨star,_,_,diff,_⟩ := particle_factor_six w pair
    have iv := particle_factor_eigen w kc lp label kr star pair.2.2 gain uv
    intro y
    have slice := ((select Φ).mp coupled).1 y
    obtain ⟨s,read⟩ := (particle_primitive_label w kc two three).mp slice
    obtain ⟨c,uc,_⟩ := ap_total w u s
    obtain ⟨d,ic,_⟩ := am_total w (ad_axis w iv) c
    have hit := (read u c).mpr uc
    have jc := other y u v c d uv hit ((read v d).mpr (ap_linear w uc iv ic))
    rcases ro_cases w c with zero|live
    · exact particle_section_rows (F':=fun x z => Φ x y z) w kc slice.1 hit zero
    exact False.elim (diff (particle_action_cancel w live ic jc))
  have rows := particle_probe_pure w kc lp two three select first second pf pg wf wg coupled
  refine ⟨⟨?_,blank f b a G' (sixth_reverse w ph) second gr⟩,
    ⟨?_,blank e a b F' ph first fr⟩⟩
  · intro zero
    obtain ⟨H',power,agree,_⟩ := rows.1.mp zero
    exact forward a F' H' fr power agree
  intro zero
  obtain ⟨H',power,agree,_⟩ := rows.2.mp zero
  exact forward b G' H' gr power agree

#print axioms particle_probe_phase
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
