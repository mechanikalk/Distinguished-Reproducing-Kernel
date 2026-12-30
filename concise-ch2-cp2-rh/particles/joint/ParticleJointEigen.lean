import ParticleTraceReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- With u, v and c the readings on three consecutive points,
    c + u = v. Subtracting b times the preceding reading leaves
    a quantity that is multiplied by a at the next point. -/
theorem particle_joint_eigen_step (w : rw_marked Q e o f M D₀ P)
    (ph : SixthPair Q e o a b) (bd : IntrinsicSum Q b d o)
    (cu : IntrinsicSum Q c u v) (du : am_mul Q e o d u i) (dv : am_mul Q e o d v j)
    (vi : IntrinsicSum Q v i s) (cj : IntrinsicSum Q c j t) :
    am_mul Q e o a s t := by
  have ra := ad_axis w ph.2.2
  obtain ⟨_,ad,_⟩ := am_total w ra d
  have neg := ag_distrib w bd ph.2.2 ad (am_zero_right w ra)
  obtain ⟨_,av,_⟩ := am_total w ra v
  obtain ⟨_,ai,_⟩ := am_total w ra i
  obtain ⟨_,as',_⟩ := am_total w ra s
  have um := (an_left w neg).mp (am_compose w ad du ai)
  have vj := ad_right w (an_group w) (ro_back w ph.2.1 bd) am_one_left dv av
  have sum := defect_assoc w (an_swap w vj) (ro_back w cu um) (an_swap w cj)
  exact am_move w as' am_refl am_refl ((an_group w).single (ag_distrib w vi av ai as') sum)

/-- Test a first-order reading against one phase. If the difference
    vanishes everywhere the original reading has that phase. Otherwise
    the difference itself is a live reading with the reciprocal phase. -/
theorem particle_joint_eigen (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : SixthPair Q e o a b)
    (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (inv : ∀ x y, R' x y ↔ S' y x)
    (pf : PowerSpace Q e o K e F') :
    MotionGain Q e o R' F' b ∨ ∃ G', PowerSpace Q e o K e G' ∧
      (∃ x z, G' x z ∧ ¬ SameRow Q z o) ∧ MotionGain Q e o R' G' a := by
  have sol : rax_solution Q e K L := rax_solution_iff.mpr
    (au_criterion.mpr ⟨o,f,M,D₀,P,w,kc,lp⟩)
  have space := particle_power_space w kc lp e
  obtain ⟨H',hp,pull⟩ := particle_space_pull space ck ((hs_same_group sol _).2.mp ck) pf
  have law := an_group w
  obtain ⟨d,bd⟩ := law.reversible.onto b o
  have rd := am_closed w (sixth_square w ph bd) (ad_axis w ph.2.2)
  let G' := SectionAdd Q H' (SectionScale Q e o d F')
  have pg : PowerSpace Q e o K e G' := space.2.1.2 _ _ hp (space.2.1.1 d F' rd pf)
  have eval : ∀ {x y u v}, R' x y → F' x u → F' y v →
      ∃ i s, am_mul Q e o d u i ∧ IntrinsicSum Q v i s ∧ G' x s := by
    intro x y u v xy fx fy
    obtain ⟨i,du,_⟩ := am_total w rd u
    obtain ⟨s,vi⟩ := law.reversible.toProbeSum.total v i
    exact ⟨i,s,du,vi,v,i,(pull x y v xy).mpr fy,⟨u,fx,du⟩,vi⟩
  obtain ⟨p,label⟩ := (particle_primitive_label w kc two three).mp pg
  rcases ro_cases w p with po|np
  · refine .inl ?_
    intro x y u v xy fx fy
    obtain ⟨_,s,du,vi,gx⟩ := eval xy fx fy
    have blank := ap_compat w (ap_null w (ra_origin w) x) am_refl (am_rev po) am_refl
    have so := ap_unique w ((label x s).mp gx) blank
    obtain ⟨_,bu,_⟩ := am_total w ph.1 u
    have sum := ad_right w law bd bu du am_zero_left
    exact am_move w bu am_refl am_refl (an_unique w (an_swap w sum)
      (an_swap w ((ag_rows w am_refl am_refl so).mp vi)))
  obtain ⟨m,pp,_⟩ := ap_total w p p
  refine .inr ⟨G',pg,⟨p,m,(label p m).mpr pp,fun mo => np ((ah_anisotropic w pp).mp mo)⟩,?_⟩
  intro x y s n xy gx gy
  obtain ⟨z,zy⟩ := dk.onto y
  have yz := (inv y z).mpr zy
  obtain ⟨u,fx⟩ := (particle_span w kc two three pf.1 x).1
  obtain ⟨v,fy⟩ := (particle_span w kc two three pf.1 y).1
  obtain ⟨c,fz⟩ := (particle_span w kc two three pf.1 z).1
  obtain ⟨_,_,du,vi,gs⟩ := eval xy fx fy
  obtain ⟨_,_,dv,cj,gn⟩ := eval yz fy fz
  obtain ⟨_,first⟩ := (particle_primitive_label w kc two three).mp pf
  obtain ⟨_,sum⟩ := law.reversible.toProbeSum.total c u
  have yv := ap_add w ((first z c).mp fz) ((first x u).mp fx) (back y z x yz ((inv x y).mp xy)) sum
  have cu := (ag_rows w am_refl am_refl (ap_unique w yv ((first y v).mp fy))).mp sum
  exact am_move w (particle_joint_eigen_step w ph bd cu du dv vi cj) am_refl
    (particle_section_single w kc two three pg.1 gs gx) (particle_section_single w kc two three pg.1 gn gy)

#print axioms particle_joint_eigen_step
#print axioms particle_joint_eigen
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
