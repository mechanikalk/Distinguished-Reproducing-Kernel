import ParticleSharedExchange
import ParticleSharedActions
import ParticleSharedOrbit
import ParticleSharedOrder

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

/-- Unordered membership in the six tables suffices. Each may
    land anywhere in the six. Neither a permutation nor a common
    target for the two readings is supplied. -/
theorem particle_shared_six (pf : PowerSpace Q e o K e F') (pg : PowerSpace Q e o K e G')
    (L : X → X → X → Prop) (f r : X) (R' W' : X → X → Prop) :
    let cycle := fun (H' I' J' : X → X → Prop) =>
      PowerSpace Q e o K r H' ∧ PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
      SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J'
    let read := fun (H' I' J' : X → X → Prop) =>
      TableAction K (AreaOutput Q e o f H') ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p → AreaOutput Q e o f J' x p
    let exactGraph := fun (H' : X → X → Prop) => ∃ I' J', cycle H' I' J' ∧ read H' I' J'
    let mirror := fun (H' C' : X → X → Prop) =>
      ∃ i k, H' e i ∧ C' e k ∧ am_star Q e o i k
    let sameCube := fun (H' C' : X → X → Prop) =>
      ∃ i k q, H' e i ∧ C' e k ∧ hs_cube Q e o i q ∧ hs_cube Q e o k q
    let closes := fun (H' : X → X → Prop) =>
      ∃ i k q, H' e i ∧ am_star Q e o i k ∧ hs_cube Q e o i q ∧ hs_cube Q e o k q
    let carries := fun (T' U' H' V' C' : X → X → Prop) =>
      ∀ x u y v, T' x u → T' y v → ∀ z,
        OuterReading Q e o U' H' x y z ↔ OuterReading Q e o V' C' u v z
    let fixed := fun (T' : X → X → Prop) => ∃ s, hs_cube Q e o s e ∧ Equivalent T' (am_mul Q e o s)
    let lands := fun (T' H' I' J' U' A' V' : X → X → Prop) =>
      carries T' U' A' V' H' ∨ carries T' U' A' V' I' ∨ carries T' U' A' V' J'
    let stays := fun (T' H' I' J' A' : X → X → Prop) =>
      (lands T' H' I' J' F' A' F' ∨ lands T' H' I' J' F' A' G') ∧
      (lands T' H' I' J' G' A' F' ∨ lands T' H' I' J' G' A' G')
    (∀ H' I' J', cycle H' I' J' → read H' I' J' →
      read I' J' H' ∧ read J' H' I' ∧
      TableAction L (AreaOutput Q e o f H') ∧ TableAction L (AreaOutput Q e o f I') ∧
      TableAction L (AreaOutput Q e o f J')) →
    (∀ T' H' I' C' D' U', TableAction K T' → exactGraph H' → exactGraph I' →
      exactGraph C' → exactGraph D' → PowerSpace Q e o K e U' →
      ¬ (carries T' F' H' U' C' ∧ carries T' G' I' U' D')) →
    (∀ H' I' J', cycle H' I' J' → read H' I' J' →
      (∀ C', exactGraph C' → (sameCube H' C' ↔
        Equivalent H' C' ∨ Equivalent I' C' ∨ Equivalent J' C')) ∧
      (closes H' ↔ mirror H' H' ∨ mirror H' I' ∨ mirror H' J')) →
    (∀ H' I' J' A' B' C', cycle H' I' J' → read H' I' J' →
      cycle A' B' C' → read A' B' C' →
      (Equivalent H' A' → Equivalent I' B' ∧ Equivalent J' C') ∧
      (mirror H' A' → mirror I' C' ∧ mirror J' B')) →
    (∀ T' H' C' D', TableAction K T' → exactGraph H' → exactGraph C' → exactGraph D' →
      (carries T' F' H' F' C' ∧ carries T' G' H' G' D' ↔
        fixed T' ∧ Equivalent H' C' ∧ Equivalent H' D')) →
    (∀ T' H' C' D', TableAction K T' → exactGraph H' → exactGraph C' → exactGraph D' →
      (carries T' F' H' G' C' ∧ carries T' G' H' F' D' ↔
        fixed (Chain (Reverse W') T') ∧ mirror H' C' ∧ mirror H' D')) →
    (∀ T' H' I' J', TableAction K T' → cycle H' I' J' → read H' I' J' →
      (stays T' H' I' J' H' ∧ stays T' H' I' J' I' ∧ stays T' H' I' J' J' ↔
        fixed T' ∨ (fixed (Chain (Reverse W') T') ∧ closes H'))) := by
  intro cycle read exactGraph mirror sameCube closes carries fixed lands stays
  intro rotate clash cubes order direct exchange T' H' I' J' kt orbit hit
  obtain ⟨goodI,goodJ,_⟩ := rotate H' I' J' orbit hit
  obtain ⟨ph,pi,pj,ih,ji,hj⟩ := orbit
  have orbit : cycle H' I' J' := ⟨ph,pi,pj,ih,ji,hj⟩
  have ci : cycle I' J' H' := ⟨pi,pj,ph,ji,hj,ih⟩
  have cj : cycle J' H' I' := ⟨pj,ph,pi,hj,ih,ji⟩
  have hH : exactGraph H' := ⟨I',J',orbit,hit⟩
  have hI : exactGraph I' := ⟨J',H',ci,goodI⟩
  have hJ : exactGraph J' := ⟨H',I',cj,goodJ⟩
  have closed := (cubes H' I' J' orbit hit).2
  constructor
  · rintro ⟨⟨left,right⟩,_,_⟩
    have target : ∀ U' V', lands T' H' I' J' U' H' V' →
        ∃ C', exactGraph C' ∧ carries T' U' H' V' C' ∧ (mirror H' C' → closes H') := by
      intro U' V' h
      rcases h with a|a|a
      · exact ⟨H',hH,a,fun m => closed.mpr (.inl m)⟩
      · exact ⟨I',hI,a,fun m => closed.mpr (.inr (.inl m))⟩
      exact ⟨J',hJ,a,fun m => closed.mpr (.inr (.inr m))⟩
    rcases left with l|l
    · obtain ⟨C',c,lc,_⟩ := target _ _ l
      rcases right with r|r
      · obtain ⟨D',d,rd,_⟩ := target _ _ r
        exact False.elim (clash _ _ _ _ _ _ kt hH hH c d pf ⟨lc,rd⟩)
      obtain ⟨D',d,rd,_⟩ := target _ _ r
      exact .inl (((direct _ _ _ _ kt hH c d).mp ⟨lc,rd⟩).1)
    obtain ⟨C',c,lc,finish⟩ := target _ _ l
    rcases right with r|r
    · obtain ⟨D',d,rd,_⟩ := target _ _ r
      obtain ⟨sc,hc,_⟩ := (exchange _ _ _ _ kt hH c d).mp ⟨lc,rd⟩
      exact .inr ⟨sc,finish hc⟩
    obtain ⟨D',d,rd,_⟩ := target _ _ r
    exact False.elim (clash _ _ _ _ _ _ kt hH hH c d pg ⟨lc,rd⟩)
  rintro (sc|⟨sc,inside⟩)
  · have keep : ∀ A', exactGraph A' → carries T' F' A' F' A' ∧ carries T' G' A' G' A' :=
      fun A' a => (direct _ _ _ _ kt a a a).mpr ⟨sc,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩
    obtain ⟨fh,gh⟩ := keep H' hH
    obtain ⟨fi,gi⟩ := keep I' hI
    obtain ⟨fj,gj⟩ := keep J' hJ
    exact ⟨⟨.inl (.inl fh),.inr (.inl gh)⟩,
      ⟨.inl (.inr (.inl fi)),.inr (.inr (.inl gi))⟩,
      ⟨.inl (.inr (.inr fj)),.inr (.inr (.inr gj))⟩⟩
  have turn : ∀ A', exactGraph A' → (mirror A' H' ∨ mirror A' I' ∨ mirror A' J') →
      stays T' H' I' J' A' := by
    intro A' a m
    rcases m with mh|mi|mj
    · obtain ⟨fh,gh⟩ := (exchange _ _ _ _ kt a hH hH).mpr ⟨sc,mh,mh⟩
      exact ⟨.inr (.inl fh),.inl (.inl gh)⟩
    · obtain ⟨fi,gi⟩ := (exchange _ _ _ _ kt a hI hI).mpr ⟨sc,mi,mi⟩
      exact ⟨.inr (.inr (.inl fi)),.inl (.inr (.inl gi))⟩
    obtain ⟨fj,gj⟩ := (exchange _ _ _ _ kt a hJ hJ).mpr ⟨sc,mj,mj⟩
    exact ⟨.inr (.inr (.inr fj)),.inl (.inr (.inr gj))⟩
  have m := closed.mp inside
  refine ⟨turn _ hH m,?_⟩
  rcases m with mh|mi|mj
  · obtain ⟨ij,ji'⟩ := (order _ _ _ _ _ _ orbit hit orbit hit).2 mh
    exact ⟨turn _ hI (.inr (.inr ij)),turn _ hJ (.inr (.inl ji'))⟩
  · obtain ⟨ih',jj⟩ := (order _ _ _ _ _ _ orbit hit ci goodI).2 mi
    exact ⟨turn _ hI (.inl ih'),turn _ hJ (.inr (.inr jj))⟩
  obtain ⟨ii,jh⟩ := (order _ _ _ _ _ _ orbit hit cj goodJ).2 mj
  exact ⟨turn _ hI (.inr (.inl ii)),turn _ hJ (.inl jh)⟩

#print axioms particle_shared_six
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
