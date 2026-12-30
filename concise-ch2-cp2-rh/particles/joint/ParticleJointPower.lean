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

/-- The trace of the sum at the two images splits into the two
    gains acting on the readings at the common starting point. -/
theorem particle_joint_read (w : rw_marked Q e o f M D₀ P)
    (eq : Equivalent F' (SectionAdd Q A' B'))
    (ga : TraceGain Q e o R' S' A' k) (gb : TraceGain Q e o R' S' B' l)
    (xy : R' x y) (xz : S' x z) (ax : A' x a) (bx : B' x b)
    (fy : F' y u) (fz : F' z v) (uv : IntrinsicSum Q u v p) :
    ∃ c d, am_mul Q e o k a c ∧ am_mul Q e o l b d ∧ IntrinsicSum Q c d p := by
  obtain ⟨i,j,ay,by',ij⟩ := (eq y u).mp fy
  obtain ⟨m,n,az,bz,mn⟩ := (eq z v).mp fz
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨c,im⟩ := add i m
  obtain ⟨d,jn⟩ := add j n
  exact ⟨c,d,ga x y z a i m c xy xz ax ay az im,gb x y z b j n d xy xz bx by' bz jn,
    raq_medial w ij mn im jn uv⟩

/-- Scalar displacement commutes with each motion. Hence the sum
    and the trace of the sum both scale by the original power.
    Distinct gains determine the two scaled readings separately,
    including when the displacement is zero. -/
theorem particle_joint_inherit (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ck : TableAction K R') (dk : TableAction K S') (diff : ¬ SameRow Q k l)
    (pf : PowerSpace Q e o K j F')
    (sa : SectionSpan Q e o (fun _ => True) K A')
    (sb : SectionSpan Q e o (fun _ => True) K B')
    (eq : Equivalent F' (SectionAdd Q A' B'))
    (ga : TraceGain Q e o R' S' A' k) (gb : TraceGain Q e o R' S' B' l) :
    PowerSpace Q e o K j A' ∧ PowerSpace Q e o K j B' := by
  have add := (an_group w).reversible.toProbeSum.total
  have both : ∀ {s x x' a b}, am_mul Q e o s x x' → A' x a → B' x b →
      ∃ m c d, rpow_at Q e o s j m ∧ am_mul Q e o m a c ∧ am_mul Q e o m b d ∧
        A' x' c ∧ B' x' d := by
    intro s x x' a b sx ax bx
    obtain ⟨f₀,ab⟩ := add a b
    obtain ⟨m,f₁,pow,mf,fx'⟩ := pf.2 s x x' f₀ sx ((eq x f₀).mpr ⟨a,b,ax,bx,ab⟩)
    obtain ⟨c,d,ax',bx',cd⟩ := (eq x' f₁).mp fx'
    obtain ⟨y,xy⟩ := ck.total x
    obtain ⟨z,xz⟩ := dk.total x
    obtain ⟨y',xy'⟩ := ck.total x'
    obtain ⟨z',xz'⟩ := dk.total x'
    have sy := (hs_action_linear w kc lp ck).2.2.2 xy xy' sx
    have sz := (hs_action_linear w kc lp dk).2.2.2 xz xz' sx
    have gain := particle_power_gain w pf.2 pow
    obtain ⟨u,fy⟩ := (particle_span w kc two three pf.1 y).1
    obtain ⟨v,fz⟩ := (particle_span w kc two three pf.1 z).1
    obtain ⟨_,mu,fy'⟩ := gain y y' u sy fy
    obtain ⟨_,mv,fz'⟩ := gain z z' v sz fz
    obtain ⟨p,uv⟩ := add u v
    have rm := ad_axis w mf
    obtain ⟨_,mp,_⟩ := am_total w rm p
    obtain ⟨i,n,ka,lb,sum⟩ := particle_joint_read w eq ga gb xy xz ax bx fy fz uv
    obtain ⟨_,_,kc',ld,sum'⟩ := particle_joint_read w eq ga gb xy' xz' ax' bx' fy' fz'
      (ag_distrib w uv mu mv mp)
    obtain ⟨_,ma,_⟩ := am_total w rm a
    obtain ⟨_,mb,_⟩ := am_total w rm b
    obtain ⟨_,mi,_⟩ := am_total w rm i
    obtain ⟨_,mn,_⟩ := am_total w rm n
    obtain ⟨ac,bd⟩ := particle_trace_cancel w diff (raq_cross w ma ka mi)
      (raq_cross w mb lb mn) kc' ld (ag_distrib w ab ma mb mf) cd (ag_distrib w sum mi mn mp) sum'
    exact ⟨m,c,d,pow,am_move w ma am_refl am_refl ac,am_move w mb am_refl am_refl bd,ax',bx'⟩
  refine ⟨⟨sa,?_⟩,⟨sb,?_⟩⟩
  · intro s x y a sx ax
    obtain ⟨_,bx⟩ := (particle_span w kc two three sb x).1
    obtain ⟨m,c,_,pow,ma,_,ay,_⟩ := both sx ax bx
    exact ⟨m,c,pow,ma,ay⟩
  intro s x y b sx bx
  obtain ⟨_,ax⟩ := (particle_span w kc two three sa x).1
  obtain ⟨m,_,d,pow,_,mb,_,by'⟩ := both sx ax bx
  exact ⟨m,d,pow,mb,by'⟩

/-- The trace splitting stays within each scaling order. Reversal
    fixes the quadratic sections and negates the cubic sections,
    selecting the corresponding pair of gains in each case. -/
theorem particle_joint_power (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (inv : ∀ x y, R' x y ↔ S' y x) :
    (∀ F', PowerSpace Q e o K r F' →
      ∃ A' B', PowerSpace Q e o K r A' ∧ PowerSpace Q e o K r B' ∧
        Equivalent F' (SectionAdd Q A' B') ∧ TraceGain Q e o R' S' A' r ∧ TraceGain Q e o R' S' B' g) ∧
    (∀ F', PowerSpace Q e o K t F' →
      ∃ A' B', PowerSpace Q e o K t A' ∧ PowerSpace Q e o K t B' ∧
        Equivalent F' (SectionAdd Q A' B') ∧ TraceGain Q e o R' S' A' h ∧ TraceGain Q e o R' S' B' e) := by
  obtain ⟨rg,he,_⟩ := particle_trace_distinct w two three neg opp
  have gg := sign_unit w neg
  have axis := ad_axis w gg
  have sq := rpow_succ (rpow_one w axis) two gg
  have cube := rpow_succ sq three (am_one_right w axis)
  constructor
  · intro F' pf
    obtain ⟨A',B',sa,sb,eq,ga,gb⟩ := particle_trace_split w kc two three ck dk back inv
      neg am_one_left neg two pf.1 (particle_power_gain w pf.2 sq)
    obtain ⟨pa,pb⟩ := particle_joint_inherit w kc lp two three ck dk rg pf sa sb eq ga gb
    exact ⟨A',B',pa,pb,eq,ga,gb⟩
  intro F' pf
  obtain ⟨A',B',sa,sb,eq,ga,gb⟩ := particle_trace_split w kc two three ck dk back inv
    neg gg (an_swap w neg) (particle_trace_twice w neg two opp) pf.1 (particle_power_gain w pf.2 cube)
  obtain ⟨pa,pb⟩ := particle_joint_inherit w kc lp two three ck dk he pf sa sb eq ga gb
  exact ⟨A',B',pa,pb,eq,ga,gb⟩

#print axioms particle_joint_read
#print axioms particle_joint_inherit
#print axioms particle_joint_power
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
