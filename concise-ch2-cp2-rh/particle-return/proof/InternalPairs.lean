import InternalCompactSections

set_option autoImplicit false
set_option genInjectivity false

-- ParticlePartnerLine
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K : X → X → X → Prop}
variable {e o f a b g r t : X}
variable {R' F' G' H' : X → X → Prop}

/-- Compare the two section values at each point by one common scalar. -/
def SectionRatio (Q : X → X → Prop) (e o : X) (F' G' : X → X → Prop) (a : X) : Prop :=
  ∀ x b c, F' x b → G' x c → am_mul Q e o a b c


/-- When a partner lies on the same section line, repeating the pairing
    acts there by the norm of the first ratio. One live value suffices.
    Its adjoint forces a live value at the partner point for cancellation. -/
theorem particle_partner_ratio (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (all : ∀ x, ∃ y, R' x y)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sg : SectionSpan Q e o (fun _ => True) K G')
    (sh : SectionSpan Q e o (fun _ => True) K H')
    (fg : PartnerRead Q e o R' F' G') (gh : PartnerRead Q e o R' G' H')
    (live : ∃ x z, F' x z ∧ ¬ SameRow Q z o)
    (ratio : SectionRatio Q e o F' G' a) (square : SectionRatio Q e o F' H' b) :
    NormAt Q e o a b := by
  obtain ⟨x,z,fz,nz⟩ := live
  obtain ⟨y,xy⟩ := all x
  obtain ⟨u,gu⟩ := (particle_span w kc two three sg x).1
  obtain ⟨v,fv⟩ := (particle_span w kc two three sf y).1
  obtain ⟨p,gp⟩ := (particle_span w kc two three sg y).1
  obtain ⟨q,hq⟩ := (particle_span w kc two three sh y).1
  have zp := fg x y z p xy fz gp
  have uq := gh x y u q xy gu hq
  have az := ratio x z u fz gu
  have av := ratio y v p fv gp
  have nv := fun vo => nz ((aq_star_zero w zp).mp ((am_zero w av).mpr (.inr vo)))
  obtain ⟨A,rA,star,_,_⟩ := am_star_total w (ad_axis w az)
  obtain ⟨_,Ap,_⟩ := am_total w rA p
  have eq := am_star_congr w (particle_grade_star_mul w star zp az Ap) uq am_refl
  obtain ⟨_,prod,_⟩ := am_total w (ad_axis w az) A
  have act := am_compose w (aq_comm w prod rA) av (am_move w Ap am_refl am_refl eq)
  have same := particle_action_cancel w nv act (square y v q fv hq)
  exact ⟨A,star,am_move w prod am_refl am_refl same⟩


/-- Adding the unit to a norm gives a live positive row. -/
theorem particle_partner_no_minus (w : rw_marked Q e o f M D₀ P)
    (neg : IntrinsicSum Q e g o) (norm : NormAt Q e o a g) : False :=
  (ro_rise w (ro_diag w (norm_pair_axis w norm)) (ro_unit w) (an_swap w neg)).2 am_refl

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticlePartnerDouble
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

/-- Following the value back through two reversals recovers its
    scalar multiple at the opposite input. The only power evaluated
    here is already supplied by the order of the original section. -/
theorem particle_partner_double (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (rev : ReverseReading K L R') (cells : ∀ x y, R' x y → K x y e ∧ L x y e)
    (neg : IntrinsicSum Q e g o) (pow : rpow_at Q e o g j l)
    (sf : PowerSpace Q e o K j F') (sg : SectionSpan Q e o (fun _ => True) K G')
    (fg : PartnerRead Q e o R' F' G')
    (sh : SectionSpan Q e o (fun _ => True) K H') (gh : PartnerRead Q e o R' G' H') :
    SectionRatio Q e o F' H' l := by
  intro x a c fx hx
  obtain ⟨s,gx,_⟩ := am_total w (an_axis w neg).1 x
  have xs := ad_right w (an_group w) neg am_one_left gx am_zero_left
  obtain ⟨y,sy⟩ := rev.1 s
  obtain ⟨p,yp⟩ := rev.1 y
  have px := an_unique w ((particle_reverse_square w kc lp rev).mp cells s y p sy yp)
    (an_swap w xs)
  obtain ⟨b,la,fs⟩ := particle_power_gain w sf.2 pow x s a gx fx
  obtain ⟨d,gy⟩ := (particle_span w kc two three sg y).1
  have hp := particle_partner_input w kc sh hx (am_rev px)
  have bc := am_star_congr w (am_star_rev w (fg s y b d sy fs gy)) (gh y p d c yp gy hp) am_refl
  exact am_move w la am_refl am_refl bc


theorem particle_partner_odd (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (rev : ReverseReading K L R') (cells : ∀ x y, R' x y → K x y e ∧ L x y e)
    (neg : IntrinsicSum Q e g o) (pow : rpow_at Q e o g j g)
    (sf : PowerSpace Q e o K j F') (sg : SectionSpan Q e o (fun _ => True) K G')
    (fg : PartnerRead Q e o R' F' G')
    (live : ∃ x z, F' x z ∧ ¬ SameRow Q z o) : ¬ ∃ a, SectionRatio Q e o F' G' a := by
  rintro ⟨a,ratio⟩
  obtain ⟨H',sh,gh⟩ := particle_partner_span w kc lp rev sg
  have square := particle_partner_double w kc lp two three rev cells neg pow sf sg fg sh gh
  exact particle_partner_no_minus w neg
    (particle_partner_ratio w kc two three rev.1 sf.1 sg sh fg gh live ratio square)


theorem particle_partner_live (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (all : ∀ x, ∃ y, R' x y) (sg : SectionSpan Q e o (fun _ => True) K G')
    (fg : PartnerRead Q e o R' F' G') (live : ∃ x z, F' x z ∧ ¬ SameRow Q z o) :
    ∃ y b, G' y b ∧ ¬ SameRow Q b o := by
  obtain ⟨x,z,fx,nz⟩ := live
  obtain ⟨y,xy⟩ := all x
  obtain ⟨b,gy⟩ := (particle_span w kc two three sg y).1
  exact ⟨y,b,gy,fun bo => nz ((aq_star_zero w (fg x y z b xy fx gy)).mp bo)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticlePartnerPhase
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

theorem particle_partner_norm (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (order : SectionOrder Q e o K j) (norm : NormAt Q e o a e)
    (pow : rpow_at Q e o a j m) : NormAt Q e o m e := by
  obtain ⟨b,ab,unit⟩ := norm
  have count := rpow_count pow
  obtain ⟨n,_,bn,_⟩ := rpow_total w (am_star_axis w (am_star_rev w ab)) count
  have fixed : rpow_at Q e o e j e :=
    rc_induct count (fun i => rpow_at Q e o e i e)
      (fun _ h => rpow_null am_unit h am_refl)
      (fun _ _ _ prev step => rpow_succ prev step am_one_left)
  exact ⟨n,particle_partner_power_star w kc two three order ab pow bn,
    (rpow_product w unit pow bn).mp fixed⟩


/-- Compare readings taken with any two admissible reversals.
    If the new reversal uses a times the old output, then the old
    partner equals the new partner multiplied by the j-th power of a. -/
theorem particle_partner_phase (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (rev : ReverseReading K L R') (cells : ∀ x y, R' x y → K x y e ∧ L x y e)
    (other : ReverseReading K L S')
    (phase : ∀ x y z, R' x y → S' x z → am_mul Q e o a y z)
    (power : rpow_at Q e o a j m)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sg : SectionSpan Q e o (fun _ => True) K G') (sh : PowerSpace Q e o K j H')
    (fg : PartnerRead Q e o R' F' G') (fh : PartnerRead Q e o S' F' H') :
    SectionRatio Q e o H' G' m := by
  intro y b c hy gy
  obtain ⟨x,p,xp,py⟩ := particle_partner_onto w kc lp rev cells y
  obtain ⟨q,xq⟩ := other.1 x
  obtain ⟨d,fx⟩ := (particle_span w kc two three sf x).1
  have hp := particle_partner_input w kc sh.1 hy (am_rev py)
  obtain ⟨v,mb,hq⟩ := particle_power_gain w sh.2 power p q b (phase x p q xp xq) hp
  have gp := particle_partner_input w kc sg gy (am_rev py)
  have vc := am_star_congr w (fh x q d v xq fx hq) (fg x p d c xp fx gp) am_refl
  exact am_move w mb am_refl am_refl vc


theorem particle_partner_global (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (rev : ReverseReading K L R') (cells : ∀ x y, R' x y → K x y e ∧ L x y e)
    (other : ReverseReading K L S') (hits : ∀ x y, S' x y → K x y e ∧ L x y e) :
    ∃ a, NormAt Q e o a e ∧
      (∀ x y z, R' x y → S' x z → am_mul Q e o a y z) ∧
      (∀ b, (∀ x y z, R' x y → S' x z → am_mul Q e o b y z) → SameRow Q b a) ∧
      ∀ j, SectionOrder Q e o K j → ∃ m, rpow_at Q e o a j m ∧ NormAt Q e o m e ∧
        ∀ F' G' H', PowerSpace Q e o K j F' →
          SectionSpan Q e o (fun _ => True) K G' → SectionSpan Q e o (fun _ => True) K H' →
          PartnerRead Q e o R' F' G' → PartnerRead Q e o S' F' H' →
          SectionRatio Q e o H' G' m ∧
          ((∃ x z, F' x z ∧ ¬ SameRow Q z o) → ∀ b, SectionRatio Q e o H' G' b → SameRow Q b m) := by
  obtain ⟨a,norm,phase,unique⟩ := particle_reverse_global w kc lp rev cells other hits
  refine ⟨a,norm,phase,unique,?_⟩
  intro j order
  obtain ⟨k,four⟩ := (an_group w).reversible.toProbeSum.total t e
  have count := ((particle_order_range w kc two three four).mp order).1
  obtain ⟨_,aa,_⟩ := (show ∃ b, am_star Q e o a b ∧ am_mul Q e o a b e from norm)
  obtain ⟨m,_,pow,_⟩ := rpow_total w (am_star_axis w aa) count
  refine ⟨m,pow,particle_partner_norm w kc two three order norm pow,?_⟩
  intro F' G' H' sf sg sh fg fh
  have ph := particle_partner_preserve w kc lp two three other hits order sf sh fh
  have ratio := particle_partner_phase w kc lp two three rev cells other phase pow sf.1 sg ph fg fh
  refine ⟨ratio,?_⟩
  intro live b test
  obtain ⟨x,z,hz,nz⟩ := particle_partner_live w kc two three other.1 sh fh live
  obtain ⟨c,gc⟩ := (particle_span w kc two three sg x).1
  exact particle_action_cancel w nz (test x z c hz gc) (ratio x z c hz gc)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticlePartnerLabels
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop} {R' F' G' : X → X → Prop}
variable {e o f u v : X}

/-- The partner of a primitive section is read at the reversed label.
    For the converse the reversed images of the two frame points separate
    labels, even before any test of the unit cells. -/
theorem particle_partner_labels (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (rev : ReverseReading K L R')
    (first : ∀ x a, F' x a ↔ ap_value Q e o x u a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x v a) :
    PartnerRead Q e o R' F' G' ↔ ∃ y, R' u y ∧ SameRow Q y v := by
  have flip : ∀ {x y p q}, R' x p → R' y q → ∀ a, ap_value Q e o x y a ↔ ap_value Q e o q p a :=
    (particle_reverse_pair w kc lp rev.1).mp rev
  constructor
  · intro partner
    obtain ⟨t,ut⟩ := rev.1 u
    obtain ⟨p,ep⟩ := rev.1 e
    obtain ⟨q,fq⟩ := rev.1 f
    have source := particle_primitive_basis w
    have target : PlaneFrame Q e o e p q :=
      ⟨source.1,(flip ep ep e).mp source.2.1,(flip fq fq e).mp source.2.2.1,
        (flip fq ep o).mp (ap_swap w source.2.2.2 am_star_zero)⟩
    have compare : ∀ x y, R' x y → ∃ a, ap_value Q e o t y a ∧ ap_value Q e o v y a := by
      intro x y xy
      obtain ⟨a,xu,_⟩ := ap_total w x u
      obtain ⟨b,yv,_⟩ := ap_total w y v
      have ab := partner x y a b xy ((first x a).mpr xu) ((second y b).mpr yv)
      exact ⟨a,(flip xy ut a).mp xu,ap_swap w yv (am_star_rev w ab)⟩
    obtain ⟨_,tp,vp⟩ := compare e p ep
    obtain ⟨_,tq,vq⟩ := compare f q fq
    exact ⟨t,ut,frame_separates w target tp vp tq vq⟩
  rintro ⟨t,ut,tv⟩ x y a b xy fa gb
  have ty := (flip xy ut a).mp ((first x a).mp fa)
  exact aq_star w (ap_compat w ty tv am_refl am_refl) ((second y b).mp gb)


/-- Resolving the whole pairing is equivalent to taking a unit label
    and a partner in the compact span under one reversal with both unit
    cells. Uniqueness recovers the second label from its section. -/
theorem particle_partner_resolution (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    PairResolution Q e o F' G' ↔
      (∃ u, ap_value Q e o u u e ∧ ∀ x a, F' x a ↔ ap_value Q e o x u a) ∧
      SectionSpan Q e o (fun _ => True) K G' ∧
      ∃ R', ReverseReading K L R' ∧ (∀ x y, R' x y → K x y e ∧ L x y e) ∧
        PartnerRead Q e o R' F' G' := by
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨r,two⟩ := add e e
  obtain ⟨_,three⟩ := add r e
  constructor
  · intro pair
    obtain ⟨u,v,basis,first,second⟩ := (particle_resolution_labels w kc lp).mp pair
    obtain ⟨R,rev,cells,uv⟩ := (particle_reverse_all w kc lp basis.2.1).mp basis
    have sg := ((particle_primitive_label w kc two three (F':=G')).mpr ⟨v,second⟩).1
    exact ⟨⟨u,basis.2.1,first⟩,sg,R,rev,cells,
      (particle_partner_labels w kc lp rev first second).mpr ⟨v,uv,am_refl⟩⟩
  rintro ⟨⟨u,uu,first⟩,sg,R,rev,cells,fg⟩
  obtain ⟨v,uv⟩ := rev.1 u
  let H := fun x a => ap_value Q e o x v a
  have second : ∀ x a, H x a ↔ ap_value Q e o x v a := fun _ _ => Iff.rfl
  have sf := ((particle_primitive_label w kc two three (F':=F')).mpr ⟨u,first⟩).1
  have sh := ((particle_primitive_label w kc two three (F':=H)).mpr ⟨v,second⟩).1
  have fh := (particle_partner_labels w kc lp rev first second).mpr ⟨v,uv,am_refl⟩
  have label := particle_partner_unique w kc lp two three rev cells sf sg sh fg fh
  exact particle_frame_resolves w ⟨u,v,particle_reverse_frame w kc lp rev cells uu uv,first,label⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleLineMotion
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop} {R' : X → X → Prop}
variable {e o f s t : X}

/-- An action fixing the unit carries the second frame direction to
    a unit multiple of itself. The same scalar acts on the second
    coordinate of every point and the first coordinate stays fixed. -/
theorem particle_line_motion (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (kr : TableAction K R') (fix : R' e e) :
    ∃ s, NormAt Q e o s e ∧
      ∀ x z a b c, R' x z → FramePoint Q e o f x a b → am_mul Q e o s b c →
        FramePoint Q e o f z a c := by
  obtain ⟨y,fy⟩ := kr.total f
  obtain ⟨keep,_,add,mul⟩ := hs_action_linear w kc lp kr
  have basis := particle_primitive_basis w
  have target : PlaneFrame Q e o e e y :=
    ⟨basis.1,basis.2.1,keep fy fy basis.2.2.1,keep fix fy basis.2.2.2⟩
  obtain ⟨s,unit,sf⟩ := frame_phase w basis target
  refine ⟨s,unit,?_⟩
  rintro x z a b c xz ⟨ra,rb,u,bf,au⟩ sb
  obtain ⟨p,ap⟩ := kr.total a
  obtain ⟨q,uq⟩ := kr.total u
  have ae := am_one_right w ra
  have pa := am_congr w (mul fix ap ae) ae am_refl am_refl
  have cf := am_compose w (aq_comm w sb rb) sf (mul fy uq bf)
  exact ⟨ra,am_closed w sb rb,q,cf,(ag_rows w pa am_refl am_refl).mp (add ap uq xz au)⟩


/-- The second coordinate of the image of f identifies the phase as a row. -/
theorem particle_line_phase_unique (w : rw_marked Q e o f M D₀ P)
    (kr : TableAction K R') (unit : NormAt Q e o s e) (other : NormAt Q e o t e)
    (first : ∀ x z a b c, R' x z → FramePoint Q e o f x a b → am_mul Q e o s b c →
      FramePoint Q e o f z a c)
    (second : ∀ x z a b c, R' x z → FramePoint Q e o f x a b → am_mul Q e o t b c →
      FramePoint Q e o f z a c) :
    SameRow Q s t := by
  obtain ⟨z,fz⟩ := kr.total f
  have point : FramePoint Q e o f f o e :=
    ⟨am_null w,am_unit,f,am_one_left,((an_group w).reversible.toProbeSum.zero (ra_origin w) f).1⟩
  obtain ⟨_,_,ss⟩ := unit
  obtain ⟨_,_,tt⟩ := other
  exact (particle_frame_unique w
    (first f z o e s fz point (am_one_right w (ad_axis w ss)))
    (second f z o e t fz point (am_one_right w (ad_axis w tt)))).2

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleLineAxis
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop} {R' : X → X → Prop}
variable {e o f : X}

/-- Test a scalar on the entire line perpendicular to the unit. -/
def AxisPhase (Q : X → X → Prop) (e o : X) (R' : X → X → Prop) (s : X) : Prop :=
  ∀ u v, ap_value Q e o u e o → R' u v → am_mul Q e o s u v


/-- The perpendicular line alone detects the unit phase acting on the
    whole plane. Cancellation takes place only at the live frame point f. -/
theorem particle_line_axis (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (kr : TableAction K R') (fix : R' e e) (s : X) :
    AxisPhase Q e o R' s ↔ NormAt Q e o s e ∧
      ∀ x z a b c, R' x z → FramePoint Q e o f x a b → am_mul Q e o s b c →
        FramePoint Q e o f z a c := by
  have basis := particle_primitive_basis w
  have nf := fun fo => basis.1 ((ah_anisotropic w basis.2.2.1).mpr fo)
  have restrict : ∀ t, NormAt Q e o t e →
      (∀ x z a b c, R' x z → FramePoint Q e o f x a b → am_mul Q e o t b c →
        FramePoint Q e o f z a c) → AxisPhase Q e o R' t := by
    rintro t ⟨_,_,prod⟩ motion u v ue uv
    obtain ⟨b,bf⟩ := (particle_primitive_perp w basis.1 nf basis.2.2.2 u).mp
      (ap_swap w ue am_star_zero)
    have point : FramePoint Q e o f u o b :=
      ⟨am_null w,ad_axis w bf,u,bf,((an_group w).reversible.toProbeSum.zero (ra_origin w) u).1⟩
    obtain ⟨c,tb,_⟩ := am_total w (ad_axis w prod) b
    obtain ⟨_,_,_,cf,oq⟩ := motion u v o b c uv point tb
    have qv := (rc_add_zero w am_refl).mp (an_swap w oq)
    exact particle_reassociate w tb bf (am_move w cf am_refl am_refl qv)
  constructor
  · intro axis
    obtain ⟨t,unit,motion⟩ := particle_line_motion w kc lp kr fix
    obtain ⟨v,fv⟩ := kr.total f
    have fe := ap_swap w basis.2.2.2 am_star_zero
    have ts := particle_action_cancel w nf (restrict t unit motion f v fe fv) (axis f v fe fv)
    obtain ⟨a,ta,prod⟩ := unit
    refine ⟨⟨a,am_star_move w ta ts am_refl,am_move w prod ts am_refl am_refl⟩,?_⟩
    intro x z a b c xz point sb
    exact motion x z a b c xz point (am_move w sb (am_rev ts) am_refl am_refl)
  exact fun h => restrict s h.1 h.2

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleLineChart
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P F' R' : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h j k p q r s t : X}

/-- The action on the second frame coordinate multiplies the chart
    coefficients by the successive powers of its scalar. Compare this
    pullback with a single scaling of the entire section. Completeness
    of the chart extends the comparison off the unit slice. -/
theorem particle_line_chart (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (order : SectionOrder Q e o K j) (sf : PowerSpace Q e o K j F')
    (chart : SectionChart Q e o f F' a b c d)
    (kr : TableAction K R') (lr : TableAction L R')
    (act : ∀ x z a b c, R' x z → FramePoint Q e o f x a b →
      am_mul Q e o s b c → FramePoint Q e o f z a c)
    (rs : Aligned Q e s) (ss : am_mul Q e o s s p) (sp : am_mul Q e o s p q)
    (rh : Aligned Q e h) :
    (∀ x y u v, R' x y → F' x u → F' y v → am_mul Q e o h u v) ↔
      (am_mul Q e o h a a ∧
        (∃ z, am_mul Q e o s b z ∧ am_mul Q e o h b z) ∧
        (∃ z, am_mul Q e o p c z ∧ am_mul Q e o h c z) ∧
        (∃ z, am_mul Q e o q d z ∧ am_mul Q e o h d z)) := by
  have space := particle_power_space w kc lp j
  obtain ⟨G',sg,pull⟩ := particle_space_pull space kr lr sf
  have pulled : ∀ B C D, am_mul Q e o s b B → am_mul Q e o p c C → am_mul Q e o q d D →
      SectionChart Q e o f G' a B C D := by
    intro B C D sb pc qd i x point
    obtain ⟨y,xy⟩ := kr.total x
    obtain ⟨l,si,_⟩ := am_total w rs i
    obtain ⟨z,fz,ray⟩ := chart l y (act x y e i l xy point si)
    exact ⟨z,(pull x y z xy).mpr fz,
      particle_dilate w ss sp sb pc qd point.2.1 (aq_comm w si point.2.1) ray⟩
  constructor
  · intro gain
    obtain ⟨A,ha,_⟩ := am_total w rh a
    obtain ⟨B,hb,_⟩ := am_total w rh b
    obtain ⟨C,hc,_⟩ := am_total w rh c
    obtain ⟨D,hd,_⟩ := am_total w rh d
    have measured : SectionChart Q e o f G' A B C D := by
      intro i x point
      obtain ⟨y,xy⟩ := kr.total x
      obtain ⟨u,fu,ray⟩ := chart i x point
      obtain ⟨v,fv⟩ := (particle_span w kc two three sf.1 y).1
      exact ⟨v,(pull x y v xy).mpr fv,particle_ray_scale w ray ha hb hc hd (gain x y u v xy fu fv)⟩
    obtain ⟨_,sb,_⟩ := am_total w rs b
    obtain ⟨_,pc,_⟩ := am_total w (am_closed w ss rs) c
    obtain ⟨_,qd,_⟩ := am_total w (am_closed w sp (am_closed w ss rs)) d
    obtain ⟨aa,bb,cc,dd⟩ := particle_chart_unique w kc two three sg.1 measured (pulled _ _ _ sb pc qd)
    exact ⟨am_move w ha am_refl am_refl aa,⟨_,sb,am_move w hb am_refl am_refl bb⟩,
      ⟨_,pc,am_move w hc am_refl am_refl cc⟩,⟨_,qd,am_move w hd am_refl am_refl dd⟩⟩
  rintro ⟨ha,⟨B,sb,hb⟩,⟨C,pc,hc⟩,⟨D,qd,hd⟩⟩ x y u v xy fu fv
  have scaled := space.2.1.1 h F' rh sf
  obtain ⟨_,_,_,_,_,_,_,_,known,_,test⟩ := particle_chart_complete w kc two three four order sg.1 sg.2
  have rows := particle_chart_unique w kc two three sg.1 known (pulled B C D sb pc qd)
  have same := (test _ scaled.1 scaled.2 a B C D (particle_chart_scale w chart ha hb hc hd)).mpr rows
  obtain ⟨u',fu',hu⟩ := (same x v).mp ((pull x y v xy).mpr fv)
  exact am_move w hu am_refl (particle_section_single w kc two three sf.1 fu' fu) am_refl

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleLineRead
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

/-- Compare the section before and after an actual shared motion. -/
def MotionGain (Q : X → X → Prop) (e o : X) (R' F' : X → X → Prop) (h : X) : Prop :=
  ∀ x y a b, R' x y → F' x a → F' y b → am_mul Q e o h a b


/-- Does every shared motion fixing the admitted unit preserve the
    scalar line of the section? No action on the other axis is specified. -/
def UnitLine (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (F' : X → X → Prop) : Prop :=
  ∀ R', TableAction K R' → TableAction L R' → R' e e → ∃ h, MotionGain Q e o R' F' h


/-- Test a proposed exponent by comparing the section gain with
    the motion measured on points perpendicular to the unit. -/
def AxisWeight (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (n : X) (F' : X → X → Prop) : Prop :=
  ∀ R', TableAction K R' → TableAction L R' → R' e e → ∀ s, AxisPhase Q e o R' s →
    ∃ h, rpow_at Q e o s n h ∧ MotionGain Q e o R' F' h


theorem particle_line_phase (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (kr : TableAction K R') (fix : R' e e) :
    ∃ s, NormAt Q e o s e ∧ AxisPhase Q e o R' s ∧
      ∀ t, AxisPhase Q e o R' t → SameRow Q t s := by
  obtain ⟨s,unit,act⟩ := particle_line_motion w kc lp kr fix
  refine ⟨s,unit,(particle_line_axis w kc lp kr fix s).mpr ⟨unit,act⟩,?_⟩
  intro t phase
  obtain ⟨other,move⟩ := (particle_line_axis w kc lp kr fix t).mp phase
  exact particle_line_phase_unique w kr other unit move act


theorem particle_line_realize (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (unit : NormAt Q e o s e) :
    ∃ R', TableAction K R' ∧ TableAction L R' ∧ R' e e ∧ AxisPhase Q e o R' s := by
  obtain ⟨R',kr,lr,fix,act⟩ := particle_transverse w kc lp unit
  exact ⟨R',kr,lr,fix,(particle_line_axis w kc lp kr fix s).mpr ⟨unit,act⟩⟩


theorem particle_line_coeff (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (order : SectionOrder Q e o K j)
    (sf : PowerSpace Q e o K j F') (chart : SectionChart Q e o f F' a b c d)
    (kr : TableAction K R') (lr : TableAction L R') (fix : R' e e)
    (phase : AxisPhase Q e o R' s) (rh : Aligned Q e h) :
    MotionGain Q e o R' F' h ↔
      (¬ SameRow Q a o → rpow_at Q e o s o h) ∧
      (¬ SameRow Q b o → rpow_at Q e o s e h) ∧
      (¬ SameRow Q c o → rpow_at Q e o s r h) ∧
      (¬ SameRow Q d o → rpow_at Q e o s t h) := by
  obtain ⟨⟨_,_,unit⟩,act⟩ := (particle_line_axis w kc lp kr fix s).mp phase
  have rs := ad_axis w unit
  obtain ⟨p,ss,_⟩ := am_total w rs s
  obtain ⟨q,sp,_⟩ := am_total w rs p
  have one := rpow_one w rs
  have pair := rpow_succ one two ss
  have cube := rpow_succ pair three sp
  have test := particle_line_chart w kc lp two three four order sf chart kr lr act rs ss sp rh
  have same : ∀ {u v x}, rpow_at Q e o s u v →
      ((∃ z, am_mul Q e o v x z ∧ am_mul Q e o h x z) ↔
        (¬ SameRow Q x o → rpow_at Q e o s u h)) := by
    intro u v x pow
    constructor
    · rintro ⟨z,vx,hx⟩ nx
      exact rpow_move w pow am_refl am_refl (particle_action_cancel w nx vx hx)
    intro ok
    obtain ⟨z,vx,_⟩ := am_total w (rpow_axis w pow) x
    refine ⟨z,vx,?_⟩
    rcases ro_cases w x with xo | nx
    · exact am_move w (am_zero_right w rh) am_refl (am_rev xo)
        (am_rev ((am_zero w vx).mpr (.inr xo)))
    exact am_move w vx (rpow_unique w pow (ok nx)) am_refl am_refl
  constructor
  · intro gain
    obtain ⟨ha,hb,hc,hd⟩ := test.mp gain
    exact ⟨(same (rpow_zero rs)).mp ⟨a,am_one_left,ha⟩,(same one).mp hb,
      (same pair).mp hc,(same cube).mp hd⟩
  rintro ⟨ha,hb,hc,hd⟩
  obtain ⟨_,ea,aa⟩ := (same (rpow_zero rs)).mpr ha
  exact test.mpr ⟨am_move w aa am_refl am_refl (am_congr w ea am_one_left am_refl am_refl),
    (same one).mpr hb,(same pair).mpr hc,(same cube).mpr hd⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleLineTurn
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

theorem particle_line_turn (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (order : SectionOrder Q e o K j)
    (sf : PowerSpace Q e o K j F') (chart : SectionChart Q e o f F' a b c d)
    (kr : TableAction K R') (lr : TableAction L R') (fix : R' e e)
    (turn : Turn Q e o i) (phase : AxisPhase Q e o R' i)
    (index : SectionOrder Q e o K n) (pow : rpow_at Q e o i n h) :
    MotionGain Q e o R' F' h ↔
      (¬ SameRow Q a o → SameRow Q o n) ∧
      (¬ SameRow Q b o → SameRow Q e n) ∧
      (¬ SameRow Q c o → SameRow Q r n) ∧
      (¬ SameRow Q d o → SameRow Q t n) := by
  have zero : SectionOrder Q e o K o := (particle_spectrum w kc two three).mpr (.inl am_refl)
  have one : SectionOrder Q e o K e := (particle_spectrum w kc two three).mpr (.inr (.inl am_refl))
  have pair : SectionOrder Q e o K r := (particle_spectrum w kc two three).mpr (.inr (.inr (.inl am_refl)))
  have cube : SectionOrder Q e o K t := (particle_spectrum w kc two three).mpr (.inr (.inr (.inr am_refl)))
  have read := particle_line_coeff w kc lp two three four order sf chart kr lr fix phase (rpow_axis w pow)
  have same : ∀ {m}, SectionOrder Q e o K m → (rpow_at Q e o i m h ↔ SameRow Q m n) :=
    fun {_} found => ⟨fun hit => (particle_phase_distinct w kc two three turn found index hit pow).mp am_refl,
      fun mn => rpow_move w pow am_refl (am_rev mn) am_refl⟩
  constructor
  · intro gain
    obtain ⟨aa,bb,cc,dd⟩ := read.mp gain
    exact ⟨fun h => (same zero).mp (aa h),fun h => (same one).mp (bb h),
      fun h => (same pair).mp (cc h),fun h => (same cube).mp (dd h)⟩
  rintro ⟨aa,bb,cc,dd⟩
  exact read.mpr ⟨fun h => (same zero).mpr (aa h),fun h => (same one).mpr (bb h),
    fun h => (same pair).mpr (cc h),fun h => (same cube).mpr (dd h)⟩


theorem particle_line_quarter (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (turn : Turn Q e o i) :
    ∃ R', TableAction K R' ∧ TableAction L R' ∧ R' e e ∧ AxisPhase Q e o R' i := by
  obtain ⟨p,_,star,_⟩ := am_star_total w (turn_axis w turn)
  exact particle_line_realize w kc lp ⟨p,star,(turn_star w turn star).2⟩


/-- A proposed weight can be checked with a single quarter turn.
    The chart test only refers to the location of nonblank entries. -/
theorem particle_line_support (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (order : SectionOrder Q e o K j)
    (sf : PowerSpace Q e o K j F') (chart : SectionChart Q e o f F' a b c d)
    (index : SectionOrder Q e o K n) :
    AxisWeight Q e o K L n F' ↔
      (¬ SameRow Q a o → SameRow Q o n) ∧
      (¬ SameRow Q b o → SameRow Q e n) ∧
      (¬ SameRow Q c o → SameRow Q r n) ∧
      (¬ SameRow Q d o → SameRow Q t n) := by
  constructor
  · intro weight
    obtain ⟨i,turn⟩ := turn_exists w
    obtain ⟨R',kr,lr,fix,phase⟩ := particle_line_quarter w kc lp turn
    obtain ⟨_,pow,gain⟩ := weight R' kr lr fix i phase
    exact (particle_line_turn w kc lp two three four order sf chart kr lr fix turn phase index pow).mp gain
  rintro ⟨aa,bb,cc,dd⟩ R' kr lr fix s phase
  obtain ⟨⟨_,_,unit⟩,_⟩ := (particle_line_axis w kc lp kr fix s).mp phase
  have count := ((particle_order_range w kc two three four).mp index).1
  obtain ⟨h,rh,pow,_⟩ := rpow_total w (ad_axis w unit) count
  exact ⟨h,pow,(particle_line_coeff w kc lp two three four order sf chart kr lr fix phase rh).mpr
    ⟨fun x => rpow_move w pow am_refl (am_rev (aa x)) am_refl,
     fun x => rpow_move w pow am_refl (am_rev (bb x)) am_refl,
     fun x => rpow_move w pow am_refl (am_rev (cc x)) am_refl,
     fun x => rpow_move w pow am_refl (am_rev (dd x)) am_refl⟩⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleLineLive
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P F' : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d j k r t : X}

/-- A live coefficient detects a live value on the actual section.
    Conversely a blank chart forces the entire section to be blank,
    including away from the slice where the chart was read. -/
theorem particle_line_live (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (order : SectionOrder Q e o K j) (sf : PowerSpace Q e o K j F')
    (chart : SectionChart Q e o f F' a b c d) :
    (∃ x z, F' x z ∧ ¬ SameRow Q z o) ↔
      (¬ SameRow Q a o) ∨ (¬ SameRow Q b o) ∨ (¬ SameRow Q c o) ∨ ¬ SameRow Q d o := by
  have cj := ((particle_order_range w kc two three four).mp order).1
  obtain ⟨G',_,sg,blank⟩ := particle_space_blank w kc two three (particle_power_space w kc lp j) sf cj
  have flat : SectionChart Q e o f G' o o o o := particle_flat_chart w (fun _ x _ => blank x)
  constructor
  · rintro ⟨x,z,hit,nz⟩
    rcases ro_cases w a with ao|na
    · rcases ro_cases w b with bo|nb
      · rcases ro_cases w c with co|nc
        · refine .inr (.inr (.inr ?_))
          intro do'
          obtain ⟨_,_,_,_,_,_,_,_,known,_,test⟩ :=
            particle_chart_complete w kc two three four order sg.1 sg.2
          have rows := particle_chart_unique w kc two three sg.1 known flat
          have zero := particle_chart_rows w chart ⟨ao,bo,co,do'⟩
          have same := (test F' sf.1 sf.2 o o o o zero).mpr rows
          exact nz (particle_section_single w kc two three sf.1 hit ((same x o).mp (blank x)))
        exact .inr (.inr (.inl nc))
      exact .inr (.inl nb)
    exact .inl na
  intro live
  rcases particle_space_test w kc two three four order sf sg blank with hit|same
  · exact hit
  obtain ⟨ao,bo,co,do'⟩ := particle_chart_unique w kc two three sg.1 (particle_chart_equiv chart same) flat
  rcases live with na|nb|nc|nd
  · exact False.elim (na ao)
  · exact False.elim (nb bo)
  · exact False.elim (nc co)
  exact False.elim (nd do')

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleLineDetect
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

theorem particle_line_detect (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (order : SectionOrder Q e o K j)
    (sf : PowerSpace Q e o K j F') (live : ∃ x z, F' x z ∧ ¬ SameRow Q z o)
    (kr : TableAction K R') (lr : TableAction L R') (fix : R' e e)
    (turn : Turn Q e o i) (phase : AxisPhase Q e o R' i) (gain : MotionGain Q e o R' F' h) :
    ∃ n, rc_count Q e o n ∧ ShellProjection Q e o j n ∧ rpow_at Q e o i n h ∧
      AxisWeight Q e o K L n F' := by
  obtain ⟨a,b,c,d,_,_,_,_,chart,slots,_⟩ := particle_chart_complete w kc two three four order sf.1 sf.2
  have rh : Aligned Q e h := by
    obtain ⟨z,fz⟩ := (particle_span w kc two three sf.1 e).1
    exact ad_axis w (gain e e z z fix fz fz)
  obtain ⟨ha,hb,hc,hd⟩ := (particle_line_coeff w kc lp two three four order sf chart kr lr fix phase rh).mp gain
  have seen : ∃ n, ShellProjection Q e o j n ∧ rpow_at Q e o i n h := by
    rcases (particle_line_live w kc lp two three four order sf chart).mp live with na|nb|nc|nd
    · exact ⟨o,slots.1 na,ha na⟩
    · exact ⟨e,slots.2.1 nb,hb nb⟩
    · exact ⟨r,slots.2.2.1 nc,hc nc⟩
    exact ⟨t,slots.2.2.2 nd,hd nd⟩
  obtain ⟨n,report,pow⟩ := seen
  have cn := rpow_count pow
  have index := (particle_spectrum w kc two three).mpr (particle_slot_index w kc two three four order cn report)
  exact ⟨n,cn,report,pow,(particle_line_support w kc lp two three four order sf chart index).mpr
    ((particle_line_turn w kc lp two three four order sf chart kr lr fix turn phase index pow).mp gain)⟩


theorem particle_line_equiv (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (order : SectionOrder Q e o K j)
    (sf : PowerSpace Q e o K j F') (live : ∃ x z, F' x z ∧ ¬ SameRow Q z o) :
    (UnitLine Q e o K L F' ↔ ∃ n, rc_count Q e o n ∧ ShellProjection Q e o j n ∧ AxisWeight Q e o K L n F') ∧
    ∀ i R', Turn Q e o i → TableAction K R' → TableAction L R' → R' e e → AxisPhase Q e o R' i →
      (UnitLine Q e o K L F' ↔ ∃ h, MotionGain Q e o R' F' h) := by
  have back : (∃ n, rc_count Q e o n ∧ ShellProjection Q e o j n ∧ AxisWeight Q e o K L n F') → UnitLine Q e o K L F' := by
    rintro ⟨n,_,_,weight⟩ R' kr lr fix
    obtain ⟨s,_,phase,_⟩ := particle_line_phase w kc lp kr fix
    obtain ⟨h,_,gain⟩ := weight R' kr lr fix s phase
    exact ⟨h,gain⟩
  have read : ∀ i R', Turn Q e o i → TableAction K R' → TableAction L R' → R' e e →
      AxisPhase Q e o R' i → (∃ h, MotionGain Q e o R' F' h) →
      ∃ n, rc_count Q e o n ∧ ShellProjection Q e o j n ∧ AxisWeight Q e o K L n F' := by
    rintro i R' turn kr lr fix phase ⟨_,gain⟩
    obtain ⟨n,cn,report,_,weight⟩ :=
      particle_line_detect w kc lp two three four order sf live kr lr fix turn phase gain
    exact ⟨n,cn,report,weight⟩
  refine ⟨⟨?_,back⟩,fun i R' turn kr lr fix phase =>
    ⟨fun line => line R' kr lr fix,fun hit => back (read i R' turn kr lr fix phase hit)⟩⟩
  intro line
  obtain ⟨i,turn⟩ := turn_exists w
  obtain ⟨R',kr,lr,fix,phase⟩ := particle_line_quarter w kc lp turn
  exact read i R' turn kr lr fix phase (line R' kr lr fix)


theorem particle_line_unique (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (order : SectionOrder Q e o K j)
    (sf : PowerSpace Q e o K j F') (live : ∃ x z, F' x z ∧ ¬ SameRow Q z o)
    (first : SectionOrder Q e o K n) (second : SectionOrder Q e o K m)
    (wn : AxisWeight Q e o K L n F') (wm : AxisWeight Q e o K L m F') :
    SameRow Q n m := by
  obtain ⟨_,_,_,_,_,_,_,_,chart,_⟩ := particle_chart_complete w kc two three four order sf.1 sf.2
  obtain ⟨a,b,c,d⟩ := (particle_line_support w kc lp two three four order sf chart first).mp wn
  obtain ⟨A,B,C,D⟩ := (particle_line_support w kc lp two three four order sf chart second).mp wm
  rcases (particle_line_live w kc lp two three four order sf chart).mp live with x|x|x|x
  · exact am_trans (am_rev (a x)) (A x)
  · exact am_trans (am_rev (b x)) (B x)
  · exact am_trans (am_rev (c x)) (C x)
  exact am_trans (am_rev (d x)) (D x)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleLineReports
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

/-- An attained exponent on a live section is a thermal report.
    Conversely every count report produces such a section. -/
theorem particle_line_reports (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (order : SectionOrder Q e o K j) (n : X) :
    (rc_count Q e o n ∧ ShellProjection Q e o j n ↔
      SectionOrder Q e o K n ∧ ∃ F', PowerSpace Q e o K j F' ∧
        (∃ x z, F' x z ∧ ¬ SameRow Q z o) ∧ AxisWeight Q e o K L n F') := by
  have cj := ((particle_order_range w kc two three four).mp order).1
  obtain ⟨h,ej⟩ := (an_group w).reversible.toProbeSum.total e j
  have move : ∀ {u v}, rc_count Q e o u → ShellProjection Q e o j u → SameRow Q u v →
      ShellProjection Q e o j v := by
    intro u v cu rep uv
    have lt := (thermal_projection_count w cj cu ej).1.mp rep
    exact (thermal_projection_count w cj (count_move w cu uv) ej).1.mpr
      (ro_lt_rows w lt uv am_refl)
  constructor
  · rintro ⟨cn,rep⟩
    have cases := particle_slot_index w kc two three four order cn rep
    have index := (particle_spectrum w kc two three).mpr cases
    refine ⟨index,?_⟩
    have build : ∀ a b c d, Aligned Q e a → Aligned Q e b → Aligned Q e c → Aligned Q e d →
        ReportSlots Q e o r t j a b c d →
        ((¬ SameRow Q a o) ∨ (¬ SameRow Q b o) ∨ (¬ SameRow Q c o) ∨ ¬ SameRow Q d o) →
        ((¬ SameRow Q a o → SameRow Q o n) ∧
          (¬ SameRow Q b o → SameRow Q e n) ∧
          (¬ SameRow Q c o → SameRow Q r n) ∧
          (¬ SameRow Q d o → SameRow Q t n)) →
        ∃ F', PowerSpace Q e o K j F' ∧ (∃ x z, F' x z ∧ ¬ SameRow Q z o) ∧
          AxisWeight Q e o K L n F' := by
      intro a b c d ra rb rc rd slots live single
      obtain ⟨F',sec,power,chart⟩ :=
        (particle_slot_iff w kc two three four order).mpr ⟨ra,rb,rc,rd,slots⟩
      have sf : PowerSpace Q e o K j F' := ⟨sec,power⟩
      exact ⟨F',sf,(particle_line_live w kc lp two three four order sf chart).mpr live,
        (particle_line_support w kc lp two three four order sf chart index).mpr single⟩
    have zero := am_null w
    have ne := am_one_live w
    rcases cases with eq|eq|eq|eq
    · exact build e o o o am_unit zero zero zero
        ⟨fun _ => move cn rep eq,fun no => (no am_refl).elim,fun no => (no am_refl).elim,fun no => (no am_refl).elim⟩
        (.inl ne)
        ⟨fun _ => am_rev eq,fun no => (no am_refl).elim,fun no => (no am_refl).elim,fun no => (no am_refl).elim⟩
    · exact build o e o o zero am_unit zero zero
        ⟨fun no => (no am_refl).elim,fun _ => move cn rep eq,fun no => (no am_refl).elim,fun no => (no am_refl).elim⟩
        (.inr (.inl ne))
        ⟨fun no => (no am_refl).elim,fun _ => am_rev eq,fun no => (no am_refl).elim,fun no => (no am_refl).elim⟩
    · exact build o o e o zero zero am_unit zero
        ⟨fun no => (no am_refl).elim,fun no => (no am_refl).elim,fun _ => move cn rep eq,fun no => (no am_refl).elim⟩
        (.inr (.inr (.inl ne)))
        ⟨fun no => (no am_refl).elim,fun no => (no am_refl).elim,fun _ => am_rev eq,fun no => (no am_refl).elim⟩
    · exact build o o o e zero zero zero am_unit
        ⟨fun no => (no am_refl).elim,fun no => (no am_refl).elim,fun no => (no am_refl).elim,fun _ => move cn rep eq⟩
        (.inr (.inr (.inr ne)))
        ⟨fun no => (no am_refl).elim,fun no => (no am_refl).elim,fun no => (no am_refl).elim,fun _ => am_rev eq⟩
  rintro ⟨index,F',sf,live,weight⟩
  have line : UnitLine Q e o K L F' := by
    intro R' kr lr fix
    obtain ⟨s,_,phase,_⟩ := particle_line_phase w kc lp kr fix
    obtain ⟨u,_,gain⟩ := weight R' kr lr fix s phase
    exact ⟨u,gain⟩
  obtain ⟨m,cm,rep,other⟩ := (particle_line_equiv w kc lp two three four order sf live).1.mp line
  have im := (particle_spectrum w kc two three).mpr (particle_slot_index w kc two three four order cm rep)
  have mn := particle_line_unique w kc lp two three four order sf live im index other weight
  exact ⟨count_move w cm mn,move cm rep mn⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleLineRatio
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

/-- Once the responding position is known the complete graph
    is fixed by a single scalar. Comparison includes the axis
    omitted by the affine chart. -/
theorem particle_line_ratio (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (order : SectionOrder Q e o K j)
    (sf : PowerSpace Q e o K j F') (sg : PowerSpace Q e o K j G')
    (live : ∃ x z, F' x z ∧ ¬ SameRow Q z o)
    (index : SectionOrder Q e o K n)
    (first : AxisWeight Q e o K L n F') (second : AxisWeight Q e o K L n G') :
    ∃ l, SectionRatio Q e o F' G' l ∧ ∀ p, SectionRatio Q e o F' G' p → SameRow Q p l := by
  obtain ⟨a,b,c,d,ra,rb,rc,rd,chart,_⟩ := particle_chart_complete w kc two three four order sf.1 sf.2
  obtain ⟨A,B,C,D,rA,rB,rC,rD,read,_,test⟩ := particle_chart_complete w kc two three four order sg.1 sg.2
  obtain ⟨aa,bb,cc,dd⟩ := (particle_line_support w kc lp two three four order sf chart index).mp first
  obtain ⟨AA,BB,CC,DD⟩ := (particle_line_support w kc lp two three four order sg read index).mp second
  have empty : ∀ {x y u l}, (¬ SameRow Q x o → SameRow Q u n) →
      (¬ SameRow Q y o → SameRow Q u n) → Aligned Q e l → ¬ SameRow Q u n →
      am_mul Q e o l x y := by
    intro x y u l left right rl diff
    have xo := (ro_cases w x).resolve_right (fun nx => diff (left nx))
    have yo := (ro_cases w y).resolve_right (fun ny => diff (right ny))
    exact am_move w (am_zero_right w rl) am_refl (am_rev xo) (am_rev yo)
  have oe := roc_next w ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  have er := roc_next w two
  have rt := roc_next w three
  have or' := ro_trans w oe er
  have et := ro_trans w er rt
  have ot := ro_trans w oe et
  have ratio : ∃ l, am_mul Q e o l a A ∧ am_mul Q e o l b B ∧
      am_mul Q e o l c C ∧ am_mul Q e o l d D := by
    rcases (particle_line_live w kc lp two three four order sf chart).mp live with na|nb|nc|nd
    · obtain ⟨l,value⟩ := ap_divide w ra rA na
      have rl := ad_axis w value
      exact ⟨l,value,
        empty bb BB rl (fun eq => ro_strict w oe (am_trans (aa na) (am_rev eq))),
        empty cc CC rl (fun eq => ro_strict w or' (am_trans (aa na) (am_rev eq))),
        empty dd DD rl (fun eq => ro_strict w ot (am_trans (aa na) (am_rev eq)))⟩
    · obtain ⟨l,value⟩ := ap_divide w rb rB nb
      have rl := ad_axis w value
      exact ⟨l,empty aa AA rl (fun eq => ro_strict w oe (am_trans eq (am_rev (bb nb)))),
        value,
        empty cc CC rl (fun eq => ro_strict w er (am_trans (bb nb) (am_rev eq))),
        empty dd DD rl (fun eq => ro_strict w et (am_trans (bb nb) (am_rev eq)))⟩
    · obtain ⟨l,value⟩ := ap_divide w rc rC nc
      have rl := ad_axis w value
      exact ⟨l,empty aa AA rl (fun eq => ro_strict w or' (am_trans eq (am_rev (cc nc)))),
        empty bb BB rl (fun eq => ro_strict w er (am_trans eq (am_rev (cc nc)))),
        value,
        empty dd DD rl (fun eq => ro_strict w rt (am_trans (cc nc) (am_rev eq)))⟩
    obtain ⟨l,value⟩ := ap_divide w rd rD nd
    have rl := ad_axis w value
    exact ⟨l,empty aa AA rl (fun eq => ro_strict w ot (am_trans eq (am_rev (dd nd)))),
      empty bb BB rl (fun eq => ro_strict w et (am_trans eq (am_rev (dd nd)))),
      empty cc CC rl (fun eq => ro_strict w rt (am_trans eq (am_rev (dd nd)))),
      value⟩
  obtain ⟨l,la,lb,lc,ld⟩ := ratio
  obtain ⟨sec,power,scaled⟩ := particle_slot_scale w sf.1 sf.2 chart la lb lc ld
  have same := (test _ sec power A B C D scaled).mpr ⟨am_refl,am_refl,am_refl,am_refl⟩
  have gain : SectionRatio Q e o F' G' l := by
    intro x u v fu gv
    obtain ⟨z,fz,lz⟩ := (same x v).mp gv
    exact am_move w lz am_refl (particle_section_single w kc two three sf.1 fz fu) am_refl
  refine ⟨l,gain,?_⟩
  intro p other
  obtain ⟨x,z,fz,nz⟩ := live
  obtain ⟨v,gv⟩ := (particle_span w kc two three sg.1 x).1
  exact particle_action_cancel w nz (other x z v fz gv) (gain x z v fz gv)


/-- Conversely a common multiplier transports every motion response. -/
theorem particle_line_scale (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (ratio : SectionRatio Q e o F' G' l) (weight : AxisWeight Q e o K L n F') :
    AxisWeight Q e o K L n G' := by
  intro R' kr lr fix s phase
  obtain ⟨h,pow,gain⟩ := weight R' kr lr fix s phase
  refine ⟨h,pow,?_⟩
  intro x y a b xy ga gb
  obtain ⟨p,fp⟩ := (particle_span w kc two three sf x).1
  obtain ⟨q,fq⟩ := (particle_span w kc two three sf y).1
  have lp := ratio x p a fp ga
  obtain ⟨u,lh,_⟩ := am_total w (ad_axis w lp) h
  exact particle_reassociate w (aq_comm w lh (rpow_axis w pow)) lp
    (am_compose w lh (gain x y p q xy fp fq) (ratio y q b fq gb))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleLinePartner
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop} {R' B' F' G' : X → X → Prop}
variable {e o f s r t j h k d m : X}

/-- Transport the entire reversal by the transverse motion. At the
    fixed unit this acts by the transverse phase on its perpendicular.
    Agreement at that one point fixes the transported reversal everywhere. -/
theorem particle_line_partner (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (rev : ReverseReading K L R') (cells : ∀ x y, R' x y → K x y e ∧ L x y e)
    (unit : NormAt Q e o s e) (kr : TableAction K B') (lr : TableAction L B') (fix : B' e e)
    (act : ∀ x z a b c, B' x z → FramePoint Q e o f x a b → am_mul Q e o s b c →
      FramePoint Q e o f z a c) :
    ∀ x y u v, B' x y → R' x u → R' y v → ∃ p, B' u p ∧ am_mul Q e o s v p := by
  let S := fun x y => ∃ a b, B' a x ∧ R' a b ∧ B' b y
  have move : ReverseReading K L S := by
    constructor
    · intro x
      obtain ⟨a,ax⟩ := kr.onto x
      obtain ⟨b,ab⟩ := rev.1 a
      obtain ⟨y,by'⟩ := kr.total b
      exact ⟨y,a,b,ax,ab,by'⟩
    rintro x y u v ⟨a,b,ax,ab,bu⟩ ⟨c,d,cy,cd,dv⟩
    obtain ⟨⟨z,ac,db⟩,h,ac',db'⟩ := rev.2 ab cd
    exact ⟨⟨z,(kr.compares ax cy z).mp ac,(kr.compares dv bu z).mp db⟩,
      h,(lr.compares ax cy h).mp ac',(lr.compares dv bu h).mp db'⟩
  have hits : ∀ x y, S x y → K x y e ∧ L x y e := by
    rintro x y ⟨a,b,ax,ab,by'⟩
    exact ⟨(kr.compares ax by' e).mp (cells a b ab).1,(lr.compares ax by' e).mp (cells a b ab).2⟩
  obtain ⟨T,other,tests,graph⟩ := particle_reverse_phase w kc lp rev cells unit
  obtain ⟨u,eu⟩ := rev.1 e
  obtain ⟨p,up⟩ := kr.total u
  have basis := particle_primitive_basis w
  have sp := (particle_line_axis w kc lp kr fix s).mpr ⟨unit,act⟩ u p
    (ap_swap w ((particle_unit_cells w kc lp).mp (cells e u eu)) am_star_zero) up
  obtain ⟨_,_,ss⟩ := unit
  have pin := particle_reverse_pin w kc lp other tests move hits basis.2.1
    ((graph e p).mpr ⟨u,eu,sp⟩) ⟨e,u,fix,eu,up⟩
  intro x y a v xy xa yv
  obtain ⟨l,al⟩ := kr.total a
  obtain ⟨z,sv,_⟩ := am_total w (ad_axis w ss) v
  have zl := pin y z l ((graph y z).mpr ⟨v,yv,sv⟩) ⟨x,a,xy,xa,al⟩
  exact ⟨l,al,am_move w sv am_refl am_refl zl⟩


/-- A partner section conjugates the gain and contributes the power
    of the transverse phase at its order. The comparison holds at every
    evaluation, including a blank reading. -/
theorem particle_line_partner_gain (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (rev : ReverseReading K L R') (cells : ∀ x y, R' x y → K x y e ∧ L x y e)
    (unit : NormAt Q e o s e) (kr : TableAction K B') (lr : TableAction L B') (fix : B' e e)
    (act : ∀ x z a b c, B' x z → FramePoint Q e o f x a b → am_mul Q e o s b c →
      FramePoint Q e o f z a c)
    (sf : SectionSpan Q e o (fun _ => True) K F') (sg : PowerSpace Q e o K j G')
    (fg : PartnerRead Q e o R' F' G')
    (gain : ∀ x y a b, B' x y → F' x a → F' y b → am_mul Q e o h a b)
    (star : am_star Q e o h k) (pow : rpow_at Q e o s j d) (mul : am_mul Q e o d k m) :
    ∀ x y a b, B' x y → G' x a → G' y b → am_mul Q e o m a b := by
  intro x y a b xy ga gb
  obtain ⟨z,u,zu,ux⟩ := particle_partner_onto w kc lp rev cells x
  obtain ⟨q,zq⟩ := kr.total z
  obtain ⟨v,qv⟩ := rev.1 q
  obtain ⟨p,up,sv⟩ := particle_line_partner w kc lp rev cells unit kr lr fix act z q u v zq zu qv
  have xp : B' x p := kr.respects ((hs_point_rows w kc lp u x).2.mp ux) am_refl up
  have py := (hs_action_linear w kc lp kr).2.1 xp xy
  obtain ⟨i,fi⟩ := (particle_span w kc two three sf z).1
  obtain ⟨l,fl⟩ := (particle_span w kc two three sf q).1
  obtain ⟨c,gc⟩ := (particle_span w kc two three sg.1 v).1
  have ia := fg z u i a zu fi (particle_partner_input w kc sg.1 ga (am_rev ux))
  have lc := fg q v l c qv fl gc
  obtain ⟨n,ka,_⟩ := am_total w (am_star_axis w (am_star_rev w star)) a
  have nc := am_star_congr w (ac_star_product w star ia (gain z q i l zq fi fl) ka) lc am_refl
  obtain ⟨l',dc,gl⟩ := particle_power_gain w sg.2 pow v p c sv gc
  have lb := particle_section_single w kc two three sg.1 (particle_partner_input w kc sg.1 gl py) gb
  exact am_compose w mul (am_move w ka am_refl am_refl nc) (am_move w dc am_refl am_refl lb)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleLineComplement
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

/-- An axis weight and its partner weight add to the homogeneous
    order. Unitarity of the first weight cancels its adjoint. -/
theorem particle_line_complement (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sf : PowerSpace Q e o K j F') (sg : PowerSpace Q e o K j G')
    (rev : ReverseReading K L R') (cells : ∀ x y, R' x y → K x y e ∧ L x y e)
    (fg : PartnerRead Q e o R' F' G') (weight : AxisWeight Q e o K L n F')
    (index : SectionOrder Q e o K n) (cm : rc_count Q e o m)
    (sum : IntrinsicSum Q n m j) : AxisWeight Q e o K L m G' := by
  intro B' kr lr fix s phase
  obtain ⟨unit,act⟩ := (particle_line_axis w kc lp kr fix s).mp phase
  obtain ⟨h,pow,gain⟩ := weight B' kr lr fix s phase
  obtain ⟨a,star,ha⟩ := particle_partner_norm w kc two three index unit pow
  obtain ⟨u,ru,su,_⟩ := rpow_total w pow.1 cm
  obtain ⟨d,uh,_⟩ := am_total w ru h
  have sd := rpow_add w su pow (an_swap w sum) uh
  have da := am_compose w uh ha (am_one_right w ru)
  exact ⟨u,su,particle_line_partner_gain w kc lp two three rev cells unit kr lr fix act sf.1 sg fg
    gain star sd da⟩


/-- Read the complementary index directly from the same thermal
    projection. Each report at this order has a unique complement. -/
theorem particle_line_gap (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (order : SectionOrder Q e o K j) (cn : rc_count Q e o n) (rep : ShellProjection Q e o j n) :
    ∃ m, rc_count Q e o m ∧ ShellProjection Q e o j m ∧ IntrinsicSum Q n m j ∧
      ∀ l, IntrinsicSum Q n l j → SameRow Q l m := by
  have cj := ((particle_order_range w kc two three four).mp order).1
  obtain ⟨h,ej⟩ := (an_group w).reversible.toProbeSum.total e j
  obtain ⟨proj,bound⟩ := thermal_projection_count w cj cn ej
  obtain ⟨m,cm,sum⟩ := bound.mp (proj.mp rep)
  obtain ⟨pu,bu⟩ := thermal_projection_count w cj cm ej
  exact ⟨m,cm,pu.mpr (bu.mpr ⟨n,cn,an_swap w sum⟩),sum,
    fun _ h => (an_group w).cancel h sum am_refl⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleLineBasis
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

/-- The first reading is against the admitted unit. The second
    completes it to a full comparison. Their weights follow from
    preservation of the first label and the complementary action. -/
theorem particle_line_basis (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) :
    ∃ x F' G', PairResolution Q e o F' G' ∧
      (∀ y a, F' y a ↔ ap_value Q e o y e a) ∧
      (∀ y a, G' y a ↔ ap_value Q e o y f a) ∧
      F' x e ∧ G' x e ∧ PowerSpace Q e o K e F' ∧ AxisWeight Q e o K L o F' ∧
      PowerSpace Q e o K e G' ∧ AxisWeight Q e o K L e G' := by
  let F' := fun x a => ap_value Q e o x e a
  let G' := fun x a => ap_value Q e o x f a
  have first : ∀ y a, F' y a ↔ ap_value Q e o y e a := fun _ _ => Iff.rfl
  have second : ∀ y a, G' y a ↔ ap_value Q e o y f a := fun _ _ => Iff.rfl
  have sf := (particle_primitive_label w kc two three).mpr ⟨e,first⟩
  have sg := (particle_primitive_label w kc two three).mpr ⟨f,second⟩
  have pair := (particle_resolution_labels w kc lp).mpr ⟨e,f,particle_primitive_basis w,first,second⟩
  obtain ⟨_,_,R',rev,cells,fg⟩ := (particle_partner_resolution w kc lp).mp pair
  obtain ⟨x,_,_,_,bf,ax⟩ := particle_frame_make w am_unit am_unit
  obtain ⟨fx,gx⟩ := ap_coordinates w ax bf am_unit
  have base : AxisWeight Q e o K L o F' := by
    intro B' kr lr fix s phase
    obtain ⟨⟨_,_,unit⟩,_⟩ := (particle_line_axis w kc lp kr fix s).mp phase
    refine ⟨e,rpow_zero (ad_axis w unit),?_⟩
    intro y z a b yz fa fb
    have keep := (hs_action_linear w kc lp kr).1 yz fix ((first y a).mp fa)
    exact am_move w am_one_left am_refl am_refl (ap_unique w keep ((first z b).mp fb))
  have zero : SectionOrder Q e o K o := (particle_spectrum w kc two three).mpr (.inl am_refl)
  have oe := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  exact ⟨x,F',G',pair,first,second,fx,gx,sf,base,sg,
    particle_line_complement w kc lp two three sf sg rev cells fg base zero (count_one w) oe⟩


theorem particle_line_constant (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) :
    ∃ H', PowerSpace Q e o K o H' ∧ AxisWeight Q e o K L o H' ∧ ∀ x, H' x e := by
  let H' := fun x z => K x o z
  have sec : SectionSpan Q e o (fun _ => True) K H' := particle_column Q e o K o
  have hit : ∀ x, H' x e := fun x => (kc _ _ _).mpr (ac_unit w (ap_null w (ra_origin w) x)).1
  have same : ∀ x z, H' x z → SameRow Q e z :=
    fun x _ hz => particle_section_single w kc two three sec (hit x) hz
  refine ⟨H',⟨sec,?_⟩,?_,hit⟩
  · intro s x y z sx hz
    exact ⟨e,e,rpow_zero (ad_axis w sx),am_move w am_one_left am_refl (same x z hz) am_refl,hit y⟩
  intro R' kr lr fix s phase
  obtain ⟨⟨_,_,unit⟩,_⟩ := (particle_line_axis w kc lp kr fix s).mp phase
  exact ⟨e,rpow_zero (ad_axis w unit),fun x y a b _ xa yb =>
    am_move w am_one_left am_refl (same x a xa) (same y b yb)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleLineProducts
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P F' G' : X → X → Prop}
variable {K : X → X → X → Prop}
variable {e o f r t : X}

/-- The quadratic and cubic coordinates come from actual compact
    sections. The two ways to form each mixed cubic agree on every
    point of the carrier, including where a coordinate vanishes. -/
theorem particle_line_products (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a) :
    ∃ A' B' C' D' U' V' W',
      SectionSpan Q e o (fun _ => True) K A' ∧ SectionSpan Q e o (fun _ => True) K B' ∧
      SectionSpan Q e o (fun _ => True) K C' ∧ SectionSpan Q e o (fun _ => True) K D' ∧
      SectionSpan Q e o (fun _ => True) K U' ∧ SectionSpan Q e o (fun _ => True) K V' ∧
      SectionSpan Q e o (fun _ => True) K W' ∧
      SectionProduct Q e o F' F' A' ∧ SectionProduct Q e o F' G' B' ∧
      SectionProduct Q e o G' G' C' ∧ SectionProduct Q e o F' A' D' ∧
      SectionProduct Q e o F' B' U' ∧ SectionProduct Q e o F' C' V' ∧
      SectionProduct Q e o G' C' W' ∧ SectionProduct Q e o G' A' U' ∧
      SectionProduct Q e o G' B' V' := by
  have cr := rc_succ (count_one w) two
  have ct := rc_succ cr three
  obtain ⟨_,hi⟩ := turn_exists w
  obtain ⟨_,_,_,_,_,ht,_⟩ := am_inverse w (am_star_axis w (rc_self w ct)) (roc_live w cr three)
  obtain ⟨A',B',C',_,sa,sb,sc,_,quad⟩ := particle_second_basis w kc two three hi ht
  obtain ⟨D',U',V',W',sd,su,sv,sw,cube⟩ := particle_third_basis w kc two three hi ht
  let atPoint := fun (x : X) (H I J : X → X → Prop) =>
    ∀ u v z, H x u → I x v → J x z → am_mul Q e o u v z
  have laws : ∀ x, atPoint x F' F' A' ∧ atPoint x F' G' B' ∧ atPoint x G' G' C' ∧
      atPoint x F' A' D' ∧ atPoint x F' B' U' ∧ atPoint x F' C' V' ∧ atPoint x G' C' W' ∧
      atPoint x G' A' U' ∧ atPoint x G' B' V' := by
    intro x
    obtain ⟨a,b,point⟩ := particle_frame_at w x
    obtain ⟨A,B,C,D,U,V,W,terms⟩ := particle_plane_terms w point.1 point.2.1
    obtain ⟨xa,xb,xc,_⟩ := quad x A B C o ⟨a,b,D,U,V,W,point,terms,am_refl⟩
    obtain ⟨xd,xu,xv,xw⟩ := cube x D U V W ⟨a,b,A,B,C,point,terms⟩
    obtain ⟨aa,ab,bb,aA,bA,aC,bC⟩ := terms
    have aB := raq_cross w (aq_comm w ab point.2.1) aa bA
    have bB := raq_cross w ab bb aC
    obtain ⟨_,_,_,bf,ax⟩ := point
    obtain ⟨xe,xf⟩ := ap_coordinates w ax bf (ad_axis w aa)
    have fa : ∀ z, F' x z → SameRow Q a z := fun z hit => ap_unique w xe ((first x z).mp hit)
    have gb : ∀ z, G' x z → SameRow Q b z := fun z hit => ap_unique w xf ((second x z).mp hit)
    have same : ∀ {H : X → X → Prop} {y}, SectionSpan Q e o (fun _ => True) K H →
        H x y → ∀ z, H x z → SameRow Q y z :=
      fun {_ _} sec hit _ other => particle_section_single w kc two three sec hit other
    have lift : ∀ {H I J : X → X → Prop} {i j k}, am_mul Q e o i j k →
        (∀ z, H x z → SameRow Q i z) → (∀ z, I x z → SameRow Q j z) →
        (∀ z, J x z → SameRow Q k z) → atPoint x H I J :=
      fun {_ _ _ _ _ _} mul left right out u v z hu iv jz =>
        am_move w mul (left u hu) (right v iv) (out z jz)
    exact ⟨lift aa fa fa (same sa xa),lift ab fa gb (same sb xb),lift bb gb gb (same sc xc),
      lift aA fa (same sa xa) (same sd xd),lift aB fa (same sb xb) (same su xu),
      lift aC fa (same sc xc) (same sv xv),lift bC gb (same sc xc) (same sw xw),
      lift bA gb (same sa xa) (same su xu),lift bB gb (same sb xb) (same sv xv)⟩
  exact ⟨A',B',C',D',U',V',W',sa,sb,sc,sd,su,sv,sw,
    fun x => (laws x).1,fun x => (laws x).2.1,fun x => (laws x).2.2.1,
    fun x => (laws x).2.2.2.1,fun x => (laws x).2.2.2.2.1,fun x => (laws x).2.2.2.2.2.1,
    fun x => (laws x).2.2.2.2.2.2.1,fun x => (laws x).2.2.2.2.2.2.2.1,
    fun x => (laws x).2.2.2.2.2.2.2.2⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleLineAdd
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop} {F' G' H' : X → X → Prop}
variable {e o f i j k l m n r t x : X}

/-- For a product attained in the span, both the scaling order and
    the transverse exponent add. The same motion tests both factors. -/
theorem particle_line_add (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sf : PowerSpace Q e o K i F') (sg : PowerSpace Q e o K j G')
    (sh : SectionSpan Q e o (fun _ => True) K H')
    (prod : SectionProduct Q e o F' G' H')
    (wf : AxisWeight Q e o K L m F') (wg : AxisWeight Q e o K L n G')
    (ij : IntrinsicSum Q i j k) (mn : IntrinsicSum Q m n l) :
    PowerSpace Q e o K k H' ∧ AxisWeight Q e o K L l H' := by
  refine ⟨⟨sh,particle_product_power w kc two three sf sg sh prod ij⟩,?_⟩
  intro R kr lr fix s phase
  obtain ⟨p,mp,gainF⟩ := wf R kr lr fix s phase
  obtain ⟨q,nq,gainG⟩ := wg R kr lr fix s phase
  obtain ⟨h,pq,_⟩ := am_total w (rpow_axis w mp) q
  refine ⟨h,rpow_add w mp nq mn pq,?_⟩
  intro x y c d xy hc hd
  obtain ⟨a,fa⟩ := (particle_span w kc two three sf.1 x).1
  obtain ⟨b,gb⟩ := (particle_span w kc two three sg.1 x).1
  obtain ⟨u,fu⟩ := (particle_span w kc two three sf.1 y).1
  obtain ⟨v,gv⟩ := (particle_span w kc two three sg.1 y).1
  exact aq_quad w (gainF x y a u xy fa fu) (gainG x y b v xy gb gv) pq
    (prod x a b c fa gb hc) (prod y u v d fu gv hd)


/-- A common unit reading witnesses the unit value of the product. -/
theorem particle_line_unit_product (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sh : SectionSpan Q e o (fun _ => True) K H')
    (prod : SectionProduct Q e o F' G' H') (fx : F' x e) (gx : G' x e) :
    H' x e := by
  obtain ⟨c,hc⟩ := (particle_span w kc two three sh x).1
  have ce := am_congr w (prod x e e c fx gx hc) am_one_left am_refl am_refl
  exact particle_section_rows w kc sh hc ce

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleLineTen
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

/-- The same two primitive readings generate all the listed
    positions. Every witness is live at one and the same point.
    The two ways of forming either mixed cubic agree everywhere. -/
theorem particle_line_ten (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) :
    ∃ x H' F' G' A' B' C' D' U' V' W',
      let hit := fun j n S' => PowerSpace Q e o K j S' ∧ AxisWeight Q e o K L n S' ∧ S' x e
      PairResolution Q e o F' G' ∧ (∀ y a, F' y a ↔ ap_value Q e o y e a) ∧
      (∀ y, H' y e) ∧ hit o o H' ∧ hit e o F' ∧ hit e e G' ∧
      hit r o A' ∧ hit r e B' ∧ hit r r C' ∧
      hit t o D' ∧ hit t e U' ∧ hit t r V' ∧ hit t t W' ∧
      SectionProduct Q e o F' F' A' ∧ SectionProduct Q e o F' G' B' ∧ SectionProduct Q e o G' G' C' ∧
      SectionProduct Q e o F' A' D' ∧ SectionProduct Q e o F' B' U' ∧ SectionProduct Q e o F' C' V' ∧
      SectionProduct Q e o G' C' W' ∧ SectionProduct Q e o G' A' U' ∧ SectionProduct Q e o G' B' V' := by
  obtain ⟨H',ph,wh,all⟩ := particle_line_constant w kc lp two three
  obtain ⟨x,F',G',pair,first,second,fx,gx,pf,wf,pg,wg⟩ := particle_line_basis w kc lp two three
  obtain ⟨A',B',C',D',U',V',W',sa,sb,sc,sd,su,sv,sw,ff,fg,gg,fa,fb,fc,gc,ga,gb⟩ :=
    particle_line_products w kc two three first second
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have oo := (zero o).1
  have oe := (zero e).1
  have er := an_swap w three
  obtain ⟨pa,wa⟩ := particle_line_add w kc two three pf pf sa ff wf wf two oo
  obtain ⟨pb,wb⟩ := particle_line_add w kc two three pf pg sb fg wf wg two oe
  obtain ⟨pc,wc⟩ := particle_line_add w kc two three pg pg sc gg wg wg two two
  obtain ⟨pd,wd⟩ := particle_line_add w kc two three pf pa sd fa wf wa er oo
  obtain ⟨pu,wu⟩ := particle_line_add w kc two three pf pb su fb wf wb er oe
  obtain ⟨pv,wv⟩ := particle_line_add w kc two three pf pc sv fc wf wc er (zero r).1
  obtain ⟨pw,ww⟩ := particle_line_add w kc two three pg pc sw gc wg wc er er
  have ax := particle_line_unit_product w kc two three sa ff fx fx
  have bx := particle_line_unit_product w kc two three sb fg fx gx
  have cx := particle_line_unit_product w kc two three sc gg gx gx
  exact ⟨x,H',F',G',A',B',C',D',U',V',W',pair,first,all,
    ⟨ph,wh,all x⟩,⟨pf,wf,fx⟩,⟨pg,wg,gx⟩,⟨pa,wa,ax⟩,⟨pb,wb,bx⟩,⟨pc,wc,cx⟩,
    ⟨pd,wd,particle_line_unit_product w kc two three sd fa fx ax⟩,
    ⟨pu,wu,particle_line_unit_product w kc two three su fb fx bx⟩,
    ⟨pv,wv,particle_line_unit_product w kc two three sv fc fx cx⟩,
    ⟨pw,ww,particle_line_unit_product w kc two three sw gc gx cx⟩,
    ff,fg,gg,fa,fb,fc,gc,ga,gb⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleLineDomain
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

/-- Enumerate the domain supplied by thermal reports. The
    ten possibilities concern pairs of observed rows only. -/
theorem particle_line_domain (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k) (j n : X) :
    (SectionOrder Q e o K j ∧ rc_count Q e o n ∧ ShellProjection Q e o j n ↔
      (SameRow Q j o ∧ SameRow Q n o) ∨
      (SameRow Q j e ∧ (SameRow Q n o ∨ SameRow Q n e)) ∨
      (SameRow Q j r ∧ (SameRow Q n o ∨ SameRow Q n e ∨ SameRow Q n r)) ∨
      (SameRow Q j t ∧ (SameRow Q n o ∨ SameRow Q n e ∨ SameRow Q n r ∨ SameRow Q n t))) := by
  have oe' := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).2
  have oe := roc_next w (an_swap w oe')
  have er := roc_next w two
  have rt := roc_next w three
  have tk := roc_next w four
  have or' := ro_trans w oe er
  have et := ro_trans w er rt
  have ot := ro_trans w oe et
  have ok := ro_trans w ot tk
  have ek := ro_trans w et tk
  have rk := ro_trans w rt tk
  have bad : ∀ {a b}, ShellProjection Q e o j n → SameRow Q j a → SameRow Q n b →
      ro_less Q e o a b → False := by
    intro a b rep ja nb lt
    have le := ((thermal_projection_iff w).mp rep).2
    exact ro_strict w (thermal_le_lt w le (ro_lt_rows w lt (am_rev ja) (am_rev nb))) am_refl
  constructor
  · rintro ⟨order,cn,rep⟩
    have cases := particle_slot_index w kc two three four order cn rep
    rcases (particle_spectrum w kc two three).mp order with jo|je|jr|jt
    · refine .inl ⟨jo,?_⟩
      rcases cases with no|ne|nr|nt
      · exact no
      · exact (bad rep jo ne oe).elim
      · exact (bad rep jo nr or').elim
      exact (bad rep jo nt ot).elim
    · refine .inr (.inl ⟨je,?_⟩)
      rcases cases with no|ne|nr|nt
      · exact .inl no
      · exact .inr ne
      · exact (bad rep je nr er).elim
      exact (bad rep je nt et).elim
    · refine .inr (.inr (.inl ⟨jr,?_⟩))
      rcases cases with no|ne|nr|nt
      · exact .inl no
      · exact .inr (.inl ne)
      · exact .inr (.inr nr)
      exact (bad rep jr nt rt).elim
    exact .inr (.inr (.inr ⟨jt,cases⟩))
  have co : rc_count Q e o o := rc_null am_refl
  have ce := count_one w
  have cr := rc_succ ce two
  have ct := rc_succ cr three
  have build : ∀ {a b h}, rc_count Q e o a → rc_count Q e o b → IntrinsicSum Q e a h →
      ro_less Q e o a k → ro_less Q e o b h → SameRow Q j a → SameRow Q n b →
      SectionOrder Q e o K j ∧ rc_count Q e o n ∧ ShellProjection Q e o j n := by
    intro a b h ca cb step ak bh ja nb
    have cj := count_move w ca (am_rev ja)
    have cn := count_move w cb (am_rev nb)
    have ej := (ag_rows w am_refl ja am_refl).mpr step
    exact ⟨(particle_order_range w kc two three four).mpr ⟨cj,ro_lt_rows w ak (am_rev ja) am_refl⟩,
      cn,(thermal_projection_count w cj cn ej).1.mpr (ro_lt_rows w bh (am_rev nb) am_refl)⟩
  rintro (⟨jo,no⟩ | ⟨je,ne⟩ | ⟨jr,nr⟩ | ⟨jt,nt⟩)
  · exact build co co oe' ok oe jo no
  · rcases ne with no|ne
    · exact build ce co two ek or' je no
    exact build ce ce two ek er je ne
  · rcases nr with no|ne|nr
    · exact build cr co (an_swap w three) rk ot jr no
    · exact build cr ce (an_swap w three) rk et jr ne
    exact build cr cr (an_swap w three) rk rt jr nr
  rcases nt with no|ne|nr|nt
  · exact build ct co (an_swap w four) tk ok jt no
  · exact build ct ce (an_swap w four) tk ek jt ne
  · exact build ct cr (an_swap w four) tk rk jt nr
  exact build ct ct (an_swap w four) tk tk jt nt

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleOrbitTests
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

/-- Compare two complete section readings after a simultaneous
    motion, allowing a single nonzero scalar at every input. -/
def SharedRay (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (F' G' : X → X → Prop) : Prop :=
  ∃ R' a, TableAction K R' ∧ TableAction L R' ∧ ¬ SameRow Q a o ∧
    ∀ x y u v, R' x y → F' x u → G' y v → am_mul Q e o a u v


/-- Can a complete perpendicular pair of unit labels both
    have blank readings on this section? -/
def FrameZeros (Q : X → X → Prop) (e o : X) (F' : X → X → Prop) : Prop :=
  ∃ u v, PlaneFrame Q e o e u v ∧ F' u o ∧ F' v o


/-- Use the same stabilizer test as UnitLine at a variable point.
    The scalar unit of both tables stays unchanged. -/
def LineAt (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (u : X) (F' : X → X → Prop) : Prop :=
  ∀ R', TableAction K R' → TableAction L R' → R' u u → ∃ h, MotionGain Q e o R' F' h

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleOrbitPower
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

/-- Use only scalar responses to a whole turn and to shared motions
    fixing some unit label. No order, chart, or zero pattern enters. -/
def ResolvedLine (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (F' : X → X → Prop) : Prop :=
  SectionSpan Q e o (fun _ => True) K F' ∧
  (∃ x z, F' x z ∧ ¬ SameRow Q z o) ∧
  (∃ i h, Turn Q e o i ∧ SectionGain Q e o F' i h) ∧
  ∃ u, ap_value Q e o u u e ∧ LineAt Q e o K L u F'


theorem particle_orbit_power (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sf : PowerSpace Q e o K j F') (sg : SectionSpan Q e o (fun _ => True) K G')
    (move : SharedRay Q e o K L F' G') : PowerSpace Q e o K j G' := by
  obtain ⟨R',a,kr,_,_,read⟩ := move
  refine ⟨sg,?_⟩
  intro s x y b sx gx
  obtain ⟨p,px⟩ := kr.onto x
  obtain ⟨q,qy⟩ := kr.onto y
  have sp := (hs_action_linear w kc lp (hs_action_reverse kr)).2.2.2 px qy sx
  obtain ⟨z,fz⟩ := (particle_span w kc two three sf.1 p).1
  obtain ⟨h,t,pow,hz,ft⟩ := sf.2 s p q z sp fz
  obtain ⟨c,gc⟩ := (particle_span w kc two three sg y).1
  have az := read p x z b px fz gx
  obtain ⟨l,ah,_⟩ := am_total w (ad_axis w az) h
  have lz := am_compose w ah hz (read q y t c qy ft gc)
  exact ⟨h,c,pow,particle_reassociate w (aq_comm w ah (rpow_axis w pow)) az lz,gc⟩


theorem particle_orbit_order (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (hit : ResolvedLine Q e o K L F') :
    ∃ j, SectionOrder Q e o K j ∧ PowerSpace Q e o K j F' ∧
      ∀ k, PowerSpace Q e o K k F' → SameRow Q k j := by
  obtain ⟨sec,⟨x,z,fx,nz⟩,⟨i,h,turn,gain⟩,_⟩ := hit
  obtain ⟨j,order,pow⟩ := (particle_phase_live w kc lp two three i h turn).mp
    ⟨F',x,z,⟨sec,gain⟩,fx,nz⟩
  have sf : PowerSpace Q e o K j F' :=
    ⟨sec,(particle_phase_grade w kc lp two three four turn order sec).mpr ⟨h,pow,gain⟩⟩
  exact ⟨j,order,sf,fun _ other => particle_order_separate w kc two three other sf fx nz⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleOrbitReference
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P F' G' : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f r t j u : X}

/-- Move the reference point to the given unit and pull the section
    back along that same motion. Conjugation transports every test
    fixing the reference point to one fixing the given unit. -/
theorem particle_orbit_reference (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sf : PowerSpace Q e o K j F') (live : ∃ x z, F' x z ∧ ¬ SameRow Q z o)
    (unit : ap_value Q e o u u e) (line : LineAt Q e o K L u F') :
    ∃ G', PowerSpace Q e o K j G' ∧ (∃ x z, G' x z ∧ ¬ SameRow Q z o) ∧
      UnitLine Q e o K L G' ∧ SharedRay Q e o K L G' F' := by
  have ee : ap_value Q e o e e e := ap_scalar w am_unit
  obtain ⟨R,kr,lr,eu⟩ := (particle_primitive_orbit w kc lp ee unit).mpr am_refl
  obtain ⟨G,sg,pull⟩ := particle_space_pull (particle_power_space w kc lp j) kr lr sf
  obtain ⟨y,b,fy,nb⟩ := live
  obtain ⟨x,xy⟩ := kr.onto y
  refine ⟨G,sg,⟨x,b,(pull x y b xy).mpr fy,nb⟩,?_,R,e,kr,lr,am_one_live w,?_⟩
  · intro S ks ls fix
    have left := action_chain (action_chain (hs_action_reverse kr) ks) kr
    have right := action_chain (action_chain (hs_action_reverse lr) ls) lr
    obtain ⟨h,gain⟩ := line _ left right ⟨e,⟨e,eu,fix⟩,eu⟩
    refine ⟨h,?_⟩
    intro p q a c pq gp gq
    obtain ⟨i,pi⟩ := kr.total p
    obtain ⟨k,qk⟩ := kr.total q
    exact gain i k a c ⟨q,⟨p,pi,pq⟩,qk⟩ ((pull p i a pi).mp gp) ((pull q k c qk).mp gq)
  intro p q a c pq gp fq
  have ac := particle_section_single w kc two three sf.1 ((pull p q a pq).mp gp) fq
  exact am_move w am_one_left am_refl am_refl ac


/-- A shared motion carries the unit and its line test together.
    The gain commutes with the common scalar on all evaluations,
    including blank ones. -/
theorem particle_orbit_push (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (move : SharedRay Q e o K L F' G') (unit : ap_value Q e o u u e)
    (line : LineAt Q e o K L u F') :
    ∃ v, ap_value Q e o v v e ∧ LineAt Q e o K L v G' := by
  obtain ⟨R,a,kr,lr,_,read⟩ := move
  obtain ⟨v,uv⟩ := kr.total u
  refine ⟨v,(particle_primitive_move w kc lp kr uv u v uv e).mp unit,?_⟩
  intro S ks ls fix
  have left := action_chain (action_chain kr ks) (hs_action_reverse kr)
  have right := action_chain (action_chain lr ls) (hs_action_reverse lr)
  obtain ⟨h,gain⟩ := line _ left right ⟨v,⟨v,uv,fix⟩,uv⟩
  refine ⟨h,?_⟩
  intro x y b c xy gx gy
  obtain ⟨p,px⟩ := kr.onto x
  obtain ⟨q,qy⟩ := kr.onto y
  obtain ⟨i,fi⟩ := (particle_span w kc two three sf p).1
  obtain ⟨k,fk⟩ := (particle_span w kc two three sf q).1
  exact raq_cross w (read p x i b px fi gx) (gain p q i k ⟨y,⟨x,px,xy⟩,qy⟩ fi fk)
    (read q y k c qy fk gy)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleOrbitRay
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop} {F' G' H' : X → X → Prop}
variable {e o f a r t : X}

/-- An actual pair of readings puts the multiplier on the scalar
    axis. Reverse both table actions and invert that multiplier. -/
theorem particle_orbit_symm (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sg : SectionSpan Q e o (fun _ => True) K G')
    (move : SharedRay Q e o K L F' G') : SharedRay Q e o K L G' F' := by
  obtain ⟨R',a,kr,lr,na,read⟩ := move
  obtain ⟨p,ep⟩ := kr.total e
  obtain ⟨i,fi⟩ := (particle_span w kc two three sf e).1
  obtain ⟨l,gl⟩ := (particle_span w kc two three sg p).1
  have ra := ad_axis w (read e p i l ep fi gl)
  obtain ⟨b,_,nb,_,_,ba,_⟩ := am_inverse w ra na
  refine ⟨Reverse R',b,hs_action_reverse kr,hs_action_reverse lr,nb,?_⟩
  intro y x v u xy gv fu
  exact particle_reassociate w ba (read x y u v xy fu gv) am_one_left


/-- Compose the motions through a common point. Evaluating the middle
    section there connects the two products at every input. -/
theorem particle_orbit_trans (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sg : SectionSpan Q e o (fun _ => True) K G')
    (sh : SectionSpan Q e o (fun _ => True) K H')
    (fg : SharedRay Q e o K L F' G') (gh : SharedRay Q e o K L G' H') :
    SharedRay Q e o K L F' H' := by
  obtain ⟨R',a,kr,lr,na,first⟩ := fg
  obtain ⟨S',b,ks,ls,nb,second⟩ := gh
  obtain ⟨p,ep⟩ := kr.total e
  obtain ⟨q,pq⟩ := ks.total p
  obtain ⟨i,fi⟩ := (particle_span w kc two three sf e).1
  obtain ⟨j,gj⟩ := (particle_span w kc two three sg p).1
  obtain ⟨k,hk⟩ := (particle_span w kc two three sh q).1
  obtain ⟨c,ab,_⟩ := am_total w (ad_axis w (first e p i j ep fi gj)) b
  have ba := aq_comm w ab (ad_axis w (second p q j k pq gj hk))
  have nc : ¬ SameRow Q c o := fun co => nb (((am_zero w ab).mp co).resolve_left na)
  refine ⟨Chain R' S',c,action_chain kr ks,action_chain lr ls,nc,?_⟩
  rintro x z u v ⟨y,xy,yz⟩ fu hv
  obtain ⟨l,gl⟩ := (particle_span w kc two three sg y).1
  exact am_compose w ba (first x y u l xy fu gl) (second y z l v yz gl hv)


/-- A live output rules out a blank ratio. A single ratio on all
    points then suffices for the identity motion on both tables. -/
theorem particle_orbit_ratio (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sg : SectionSpan Q e o (fun _ => True) K G')
    (liveG : ∃ x z, G' x z ∧ ¬ SameRow Q z o)
    (ratio : SectionRatio Q e o F' G' a) : SharedRay Q e o K L F' G' := by
  obtain ⟨x,z,gz,nz⟩ := liveG
  obtain ⟨u,fu⟩ := (particle_span w kc two three sf x).1
  have na : ¬ SameRow Q a o := fun ao => nz ((am_zero w (ratio x u z fu gz)).mpr (.inl ao))
  obtain ⟨kr,lr⟩ := section_rows w kc lp
  exact ⟨SameRow Q,a,kr,lr,na,fun p q b c pq fb gc =>
    ratio p b c fb (particle_partner_input w kc sg gc (am_rev pq))⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleOrbitTransport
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

theorem particle_orbit_marked (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (sf : PowerSpace Q e o K j F') (live : ∃ x z, F' x z ∧ ¬ SameRow Q z o)
    (weight : AxisWeight Q e o K L n F') : ResolvedLine Q e o K L F' := by
  obtain ⟨i,turn⟩ := turn_exists w
  obtain ⟨x,z,fx,nz⟩ := live
  obtain ⟨_,_,pow,_,_⟩ := sf.2 e x x z am_one_left fx
  obtain ⟨u,_,iu,_⟩ := rpow_total w (turn_axis w turn) (rpow_count pow)
  refine ⟨sf.1,⟨x,z,fx,nz⟩,⟨i,u,turn,particle_power_gain w sf.2 iu⟩,e,ap_scalar w am_unit,?_⟩
  intro R' kr lr fix
  obtain ⟨s,_,phase,_⟩ := particle_line_phase w kc lp kr fix
  obtain ⟨h,_,gain⟩ := weight R' kr lr fix s phase
  exact ⟨h,gain⟩


theorem particle_orbit_preserve (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (hit : ResolvedLine Q e o K L F') (sg : SectionSpan Q e o (fun _ => True) K G')
    (move : SharedRay Q e o K L F' G') : ResolvedLine Q e o K L G' := by
  obtain ⟨j,order,sf,_⟩ := particle_orbit_order w kc lp two three four hit
  have pg := particle_orbit_power w kc lp two three sf sg move
  obtain ⟨u,unit,line⟩ := hit.2.2.2
  have target := particle_orbit_push w kc lp two three sf.1 move unit line
  obtain ⟨i,turn⟩ := turn_exists w
  have count := ((particle_order_range w kc two three four).mp order).1
  obtain ⟨l,_,il,_⟩ := rpow_total w (turn_axis w turn) count
  refine ⟨sg,?_,⟨i,l,turn,particle_power_gain w pg.2 il⟩,target⟩
  obtain ⟨x,z,fx,nz⟩ := hit.2.1
  obtain ⟨R',a,kr,_,na,read⟩ := move
  obtain ⟨y,xy⟩ := kr.total x
  obtain ⟨b,gy⟩ := (particle_span w kc two three sg y).1
  exact ⟨y,b,gy,fun bo => ((am_zero w (read x y z b xy fx gy)).mp bo).elim na nz⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleOrbitIndex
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

/-- Pull a section back to the marked label. Any other section
    displaying its two measured indices gives a representative. -/
theorem particle_orbit_index (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (hit : ResolvedLine Q e o K L F') (sf : PowerSpace Q e o K j F') :
    ∃ n, rc_count Q e o n ∧ ShellProjection Q e o j n ∧
      ∀ d h G', SameRow Q j d → SameRow Q n h →
        PowerSpace Q e o K d G' → AxisWeight Q e o K L h G' →
        (∃ x z, G' x z ∧ ¬ SameRow Q z o) → SharedRay Q e o K L G' F' := by
  obtain ⟨u,unit,line⟩ := hit.2.2.2
  have order : SectionOrder Q e o K j := ⟨F',sf.1,hit.2.1,sf.2⟩
  obtain ⟨S',ps,sl,fixed,move⟩ := particle_orbit_reference w kc lp two three sf hit.2.1 unit line
  obtain ⟨n,cn,rep,ws⟩ := (particle_line_equiv w kc lp two three four order ps sl).1.mp fixed
  have idx := ((particle_line_reports w kc lp two three four order n).mp ⟨cn,rep⟩).1
  refine ⟨n,cn,rep,?_⟩
  intro d h G' jd nh pg wg gl
  have pg' : PowerSpace Q e o K j G' := ⟨pg.1,particle_power_rows w pg.2 (am_rev jd)⟩
  have wg' : AxisWeight Q e o K L n G' := by
    intro R' kr lr fix s phase
    obtain ⟨p,pow,gain⟩ := wg R' kr lr fix s phase
    exact ⟨p,rpow_move w pow am_refl (am_rev nh) am_refl,gain⟩
  obtain ⟨a,ratio,_⟩ := particle_line_ratio w kc lp two three four order pg' ps gl idx wg' ws
  have compare := particle_orbit_ratio w kc lp two three pg.1 ps.1 sl ratio
  exact particle_orbit_trans w kc two three pg.1 ps.1 sf.1 compare move

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleOrbitProduct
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

theorem particle_orbit_product (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sf : SectionSpan Q e o (fun _ => True) K F') (sg : SectionSpan Q e o (fun _ => True) K G')
    (sh : SectionSpan Q e o (fun _ => True) K H') (sc : SectionSpan Q e o (fun _ => True) K C')
    (left : SectionProduct Q e o F' G' H') (right : SectionProduct Q e o A' B' C')
    (fa : SectionMove R' F' A') (gb : SectionMove R' G' B') : SectionMove R' H' C' := by
  intro x y xy z
  obtain ⟨a,fx⟩ := (particle_span w kc two three sf x).1
  obtain ⟨b,gx⟩ := (particle_span w kc two three sg x).1
  have same : ∀ u v, H' x u → C' y v → SameRow Q u v :=
    fun u v hx cy => am_congr w (left x a b u fx gx hx)
      (right y a b v ((fa xy a).mp fx) ((gb xy b).mp gx) cy) am_refl am_refl
  constructor
  · intro hx
    obtain ⟨v,cy⟩ := (particle_span w kc two three sc y).1
    exact particle_section_rows w kc sc cy (am_rev (same z v hx cy))
  intro cy
  obtain ⟨u,hx⟩ := (particle_span w kc two three sh x).1
  exact particle_section_rows w kc sh hx (same u z hx cy)


theorem particle_orbit_motion (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (sg : SectionSpan Q e o (fun _ => True) K G')
    (kr : TableAction K R') (lr : TableAction L R') (read : SectionMove R' F' G') :
    SharedRay Q e o K L F' G' :=
  ⟨R',e,kr,lr,am_one_live w,fun _ _ u _ xy fx gy =>
    am_move w am_one_left am_refl am_refl
      (particle_section_single w kc two three sg ((read xy u).mp fx) gy)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleOrbitSwap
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

/-- A single symmetry of both tables exchanges all four pairs,
    with no output rescaling. The constant and the product of
    the primitive pair retain all their readings. -/
theorem particle_orbit_swap (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sh : SectionSpan Q e o (fun _ => True) K H') (sf : SectionSpan Q e o (fun _ => True) K F')
    (sg : SectionSpan Q e o (fun _ => True) K G') (sa : SectionSpan Q e o (fun _ => True) K A')
    (sb : SectionSpan Q e o (fun _ => True) K B') (sc : SectionSpan Q e o (fun _ => True) K C')
    (sd : SectionSpan Q e o (fun _ => True) K D') (su : SectionSpan Q e o (fun _ => True) K U')
    (sv : SectionSpan Q e o (fun _ => True) K V') (sw : SectionSpan Q e o (fun _ => True) K W')
    (pair : PairResolution Q e o F' G') (all : ∀ y, H' y e)
    (ff : SectionProduct Q e o F' F' A') (fg : SectionProduct Q e o F' G' B')
    (gg : SectionProduct Q e o G' G' C') (fa : SectionProduct Q e o F' A' D')
    (fb : SectionProduct Q e o F' B' U')
    (gc : SectionProduct Q e o G' C' W')
    (gb : SectionProduct Q e o G' B' V') :
    ∃ R', TableAction K R' ∧ TableAction L R' ∧
      SectionMove R' H' H' ∧ SectionMove R' B' B' ∧
      SectionMove R' F' G' ∧ SectionMove R' G' F' ∧
      SectionMove R' A' C' ∧ SectionMove R' C' A' ∧
      SectionMove R' D' W' ∧ SectionMove R' W' D' ∧
      SectionMove R' U' V' ∧ SectionMove R' V' U' := by
  obtain ⟨u,v,frame,first,second⟩ := (particle_resolution_labels w kc lp).mp pair
  obtain ⟨_,_,_,_,_,_,_,R',kr,lr,_,_,swap⟩ := particle_primitive_swap w kc lp frame first second
  have fg' : SectionMove R' F' G' := fun {_ _} xy z => (swap _ _ xy z).1
  have gf' : SectionMove R' G' F' := fun {_ _} xy z => (swap _ _ xy z).2
  have ac : SectionMove R' A' C' := particle_orbit_product w kc two three sf sf sa sc ff gg fg' fg'
  have ca : SectionMove R' C' A' := particle_orbit_product w kc two three sg sg sc sa gg ff gf' gf'
  have gf : SectionProduct Q e o G' F' B' :=
    fun x a b c g f' u => aq_comm w (fg x b a c f' g u) (particle_section_aligned w kc sg g)
  have bb : SectionMove R' B' B' := particle_orbit_product w kc two three sf sg sb sb fg gf fg' gf'
  refine ⟨R',kr,lr,?_,bb,fg',gf',ac,ca,
    particle_orbit_product w kc two three sf sa sd sw fa gc fg' ac,
    particle_orbit_product w kc two three sg sc sw sd gc fa gf' ca,
    particle_orbit_product w kc two three sf sb su sv fb gb fg' bb,
    particle_orbit_product w kc two three sg sb sv su gb fb gf' bb⟩
  intro x y _ z
  exact ⟨fun hx => particle_section_rows w kc sh (all y)
    (particle_section_single w kc two three sh (all x) hx),
    fun hy => particle_section_rows w kc sh (all x)
      (particle_section_single w kc two three sh (all y) hy)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleOrbitZeros
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P F' G' H' : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f r t : X}

/-- A joint table action carries both the frame and the blank
    readings. A live common multiplier reflects blankness as well. -/
theorem particle_orbit_zeros (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sg : SectionSpan Q e o (fun _ => True) K G')
    (move : SharedRay Q e o K L F' G') :
    FrameZeros Q e o F' ↔ FrameZeros Q e o G' := by
  obtain ⟨R',a,kr,_,live,gain⟩ := move
  have blank : ∀ x y, R' x y → (F' x o ↔ G' y o) := by
    intro x y xy
    constructor
    · intro fx
      obtain ⟨v,gy⟩ := (particle_span w kc two three sg y).1
      exact particle_section_rows w kc sg gy ((am_zero w (gain x y o v xy fx gy)).mpr (.inr am_refl))
    intro gy
    obtain ⟨u,fx⟩ := (particle_span w kc two three sf x).1
    exact particle_section_rows w kc sf fx
      (((am_zero w (gain x y u o xy fx gy)).mp am_refl).resolve_left live)
  have frame : ∀ x y u v, R' x u → R' y v →
      (PlaneFrame Q e o e x y ↔ PlaneFrame Q e o e u v) := by
    intro x y u v xu yv
    have xx := particle_primitive_move w kc lp kr xu x u xu e
    have yy := particle_primitive_move w kc lp kr yv y v yv e
    have xy := particle_primitive_move w kc lp kr yv x u xu o
    exact ⟨fun b => ⟨b.1,xx.mp b.2.1,yy.mp b.2.2.1,xy.mp b.2.2.2⟩,
      fun b => ⟨b.1,xx.mpr b.2.1,yy.mpr b.2.2.1,xy.mpr b.2.2.2⟩⟩
  constructor
  · rintro ⟨x,y,basis,fx,fy⟩
    obtain ⟨u,xu⟩ := kr.total x
    obtain ⟨v,yv⟩ := kr.total y
    exact ⟨u,v,(frame x y u v xu yv).mp basis,(blank x u xu).mp fx,(blank y v yv).mp fy⟩
  rintro ⟨u,v,basis,gu,gv⟩
  obtain ⟨x,xu⟩ := kr.onto u
  obtain ⟨y,yv⟩ := kr.onto v
  exact ⟨x,y,(frame x y u v xu yv).mpr basis,(blank x u xu).mpr gu,(blank y v yv).mpr gv⟩


/-- A resolving coordinate cannot vanish on a full frame.
    The two comparisons would force its unit label to be the origin. -/
theorem particle_orbit_axis (w : rw_marked Q e o f M D₀ P)
    (pair : PairResolution Q e o F' G') : ¬ FrameZeros Q e o F' := by
  obtain ⟨x,_,labels,first,_⟩ := (particle_resolution_labels w
    (K:=ac_compact Q e o) (L:=ac_partner Q e o) (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl)).mp pair
  rintro ⟨u,v,basis,fu,fv⟩
  have xu := ap_swap w ((first u o).mp fu) am_star_zero
  have xv := ap_swap w ((first v o).mp fv) am_star_zero
  have xo := frame_separates w basis xu (ap_zero w u) xv (ap_zero w v)
  exact labels.1 ((ah_anisotropic w labels.2.1).mpr xo)


/-- The blank locus of an actual product is the union of the blank
    loci of its two factors, for all representatives of a point. -/
theorem particle_orbit_product_zero (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sg : SectionSpan Q e o (fun _ => True) K G')
    (sh : SectionSpan Q e o (fun _ => True) K H')
    (prod : SectionProduct Q e o F' G' H') (x : X) :
    H' x o ↔ F' x o ∨ G' x o := by
  obtain ⟨a,fa⟩ := (particle_span w kc two three sf x).1
  obtain ⟨b,gb⟩ := (particle_span w kc two three sg x).1
  obtain ⟨c,hc⟩ := (particle_span w kc two three sh x).1
  constructor
  · intro ho
    rcases (am_zero w (prod x a b o fa gb ho)).mp am_refl with ao|bo
    · exact .inl (particle_section_rows w kc sf fa ao)
    exact .inr (particle_section_rows w kc sg gb bo)
  rintro (fo | go)
  · exact particle_section_rows w kc sh hc ((am_zero w (prod x o b c fo gb hc)).mpr (.inl am_refl))
  exact particle_section_rows w kc sh hc ((am_zero w (prod x a o c fa go hc)).mpr (.inr am_refl))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleOrbitPatterns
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

/-- Pure powers cannot vanish on a full unit frame. A mixed
    product vanishes at both members of the original frame. -/
theorem particle_orbit_patterns (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sh : SectionSpan Q e o (fun _ => True) K H') (sf : SectionSpan Q e o (fun _ => True) K F')
    (sg : SectionSpan Q e o (fun _ => True) K G') (sa : SectionSpan Q e o (fun _ => True) K A')
    (sb : SectionSpan Q e o (fun _ => True) K B') (sd : SectionSpan Q e o (fun _ => True) K D')
    (su : SectionSpan Q e o (fun _ => True) K U')
    (pair : PairResolution Q e o F' G') (all : ∀ y, H' y e)
    (ff : SectionProduct Q e o F' F' A') (fg : SectionProduct Q e o F' G' B')
    (fa : SectionProduct Q e o F' A' D') (fb : SectionProduct Q e o F' B' U') :
    (¬ FrameZeros Q e o H') ∧ (¬ FrameZeros Q e o F') ∧
    (¬ FrameZeros Q e o A') ∧ FrameZeros Q e o B' ∧
    (¬ FrameZeros Q e o D') ∧ FrameZeros Q e o U' := by
  have nf := particle_orbit_axis w pair
  have a := particle_orbit_product_zero w kc two three sf sf sa ff
  have b := particle_orbit_product_zero w kc two three sf sg sb fg
  have d := particle_orbit_product_zero w kc two three sf sa sd fa
  have h := particle_orbit_product_zero w kc two three sf sb su fb
  have az : ∀ x, A' x o → F' x o := fun x hit => ((a x).mp hit).elim (fun z => z) (fun z => z)
  have dz : ∀ x, D' x o → F' x o := fun x hit => ((d x).mp hit).elim (fun z => z) (az x)
  obtain ⟨u,v,frame,first,second⟩ := (particle_resolution_labels w kc lp).mp pair
  obtain ⟨_,fv,gu,_⟩ := particle_primitive_swap w kc lp frame first second
  have bu := (b u).mpr (.inr gu)
  have bv := (b v).mpr (.inl fv)
  refine ⟨?_,nf,?_,⟨u,v,frame,bu,bv⟩,?_,
    ⟨u,v,frame,(h u).mpr (.inr bu),(h v).mpr (.inr bv)⟩⟩
  · rintro ⟨p,_,_,hp,_⟩
    exact am_one_live w (particle_section_single w kc two three sh (all p) hp)
  · rintro ⟨p,q,basis,ap,aq⟩
    exact nf ⟨p,q,basis,az p ap,az q aq⟩
  rintro ⟨p,q,basis,dp,dq⟩
  exact nf ⟨p,q,basis,dz p dp,dz q dq⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleOrbitCover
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

/-- The primitive interchange moves all ten product witnesses
    in one operation. Moving a reference back to the marked point
    then places every resolved line among the six representatives. -/
theorem particle_orbit_cover (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k) :
    ∃ x H' F' G' A' B' C' D' U' V' W',
      let hit := fun j n S' => PowerSpace Q e o K j S' ∧ AxisWeight Q e o K L n S' ∧ S' x e
      PairResolution Q e o F' G' ∧ (∀ y a, F' y a ↔ ap_value Q e o y e a) ∧
      (∀ y, H' y e) ∧ hit o o H' ∧ hit e o F' ∧ hit e e G' ∧
      hit r o A' ∧ hit r e B' ∧ hit r r C' ∧
      hit t o D' ∧ hit t e U' ∧ hit t r V' ∧ hit t t W' ∧
      SectionProduct Q e o F' F' A' ∧ SectionProduct Q e o F' G' B' ∧ SectionProduct Q e o G' G' C' ∧
      SectionProduct Q e o F' A' D' ∧ SectionProduct Q e o F' B' U' ∧ SectionProduct Q e o F' C' V' ∧
      SectionProduct Q e o G' C' W' ∧ SectionProduct Q e o G' A' U' ∧ SectionProduct Q e o G' B' V' ∧
      (∃ R', TableAction K R' ∧ TableAction L R' ∧
        SectionMove R' H' H' ∧ SectionMove R' B' B' ∧
        SectionMove R' F' G' ∧ SectionMove R' G' F' ∧
        SectionMove R' A' C' ∧ SectionMove R' C' A' ∧
        SectionMove R' D' W' ∧ SectionMove R' W' D' ∧
        SectionMove R' U' V' ∧ SectionMove R' V' U') ∧
      ((¬ FrameZeros Q e o H') ∧ (¬ FrameZeros Q e o F') ∧
        (¬ FrameZeros Q e o A') ∧ FrameZeros Q e o B' ∧
        (¬ FrameZeros Q e o D') ∧ FrameZeros Q e o U') ∧
      ∀ S' j, ResolvedLine Q e o K L S' → PowerSpace Q e o K j S' →
        (SameRow Q j o ∧ SharedRay Q e o K L H' S') ∨
        (SameRow Q j e ∧ SharedRay Q e o K L F' S') ∨
        (SameRow Q j r ∧ (SharedRay Q e o K L A' S' ∨ SharedRay Q e o K L B' S')) ∨
        (SameRow Q j t ∧ (SharedRay Q e o K L D' S' ∨ SharedRay Q e o K L U' S')) := by
  obtain ⟨x,H',F',G',A',B',C',D',U',V',W',pair,first,all,
    hh,hf,hg,ha,hb,hc,hd,hu,hv,hw,ff,fg,gg,fa,fb,fc,gc,ga,gb⟩ := particle_line_ten w kc lp two three
  have swap := particle_orbit_swap w kc lp two three hh.1.1 hf.1.1 hg.1.1 ha.1.1 hb.1.1
    hc.1.1 hd.1.1 hu.1.1 hv.1.1 hw.1.1 pair all ff fg gg fa fb gc gb
  have zeros := particle_orbit_patterns w kc lp two three hh.1.1 hf.1.1 hg.1.1 ha.1.1 hb.1.1
    hd.1.1 hu.1.1 pair all ff fg fa fb
  refine ⟨x,H',F',G',A',B',C',D',U',V',W',pair,first,all,
    hh,hf,hg,ha,hb,hc,hd,hu,hv,hw,ff,fg,gg,fa,fb,fc,gc,ga,gb,swap,zeros,?_⟩
  obtain ⟨R',kr,lr,_,_,fg',_,ac,_,dw,_,uv,_⟩ := swap
  intro S' j hit sj
  obtain ⟨n,cn,report,read⟩ := particle_orbit_index w kc lp two three four hit sj
  have order : SectionOrder Q e o K j := ⟨S',sj.1,hit.2.1,sj.2⟩
  have atIndex : ∀ {d m T'}, SameRow Q j d → SameRow Q n m →
      (PowerSpace Q e o K d T' ∧ AxisWeight Q e o K L m T' ∧ T' x e) →
      SharedRay Q e o K L T' S' := fun {_ _ _} jd nm entry =>
    read _ _ _ jd nm entry.1 entry.2.1 ⟨x,e,entry.2.2,am_one_live w⟩
  have via : ∀ {I' J'}, SectionSpan Q e o (fun _ => True) K I' →
      SectionSpan Q e o (fun _ => True) K J' → SectionMove R' I' J' →
      SharedRay Q e o K L J' S' → SharedRay Q e o K L I' S' := fun {_ _} si sk motion rest =>
    particle_orbit_trans w kc two three si sk sj.1 (particle_orbit_motion w kc two three sk kr lr motion) rest
  rcases (particle_line_domain w kc two three four j n).mp ⟨order,cn,report⟩ with
    ⟨jo,no⟩|⟨je,no|ne⟩|⟨jr,no|ne|nr⟩|⟨jt,no|ne|nr|nt⟩
  · exact .inl ⟨jo,atIndex jo no hh⟩
  · exact .inr (.inl ⟨je,atIndex je no hf⟩)
  · exact .inr (.inl ⟨je,via hf.1.1 hg.1.1 fg' (atIndex je ne hg)⟩)
  · exact .inr (.inr (.inl ⟨jr,.inl (atIndex jr no ha)⟩))
  · exact .inr (.inr (.inl ⟨jr,.inr (atIndex jr ne hb)⟩))
  · exact .inr (.inr (.inl ⟨jr,.inl (via ha.1.1 hc.1.1 ac (atIndex jr nr hc))⟩))
  · exact .inr (.inr (.inr ⟨jt,.inl (atIndex jt no hd)⟩))
  · exact .inr (.inr (.inr ⟨jt,.inr (atIndex jt ne hu)⟩))
  · exact .inr (.inr (.inr ⟨jt,.inr (via hu.1.1 hv.1.1 uv (atIndex jt nr hv))⟩))
  exact .inr (.inr (.inr ⟨jt,.inl (via hd.1.1 hw.1.1 dw (atIndex jt nt hw))⟩))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleOrbitSplit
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

theorem particle_orbit_six (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k) :
    ∃ H' F' A' B' D' U',
      (ResolvedLine Q e o K L H' ∧ PowerSpace Q e o K o H' ∧ ¬ FrameZeros Q e o H') ∧
      (ResolvedLine Q e o K L F' ∧ PowerSpace Q e o K e F' ∧ ¬ FrameZeros Q e o F') ∧
      (ResolvedLine Q e o K L A' ∧ PowerSpace Q e o K r A' ∧ ¬ FrameZeros Q e o A') ∧
      (ResolvedLine Q e o K L B' ∧ PowerSpace Q e o K r B' ∧ FrameZeros Q e o B') ∧
      (ResolvedLine Q e o K L D' ∧ PowerSpace Q e o K t D' ∧ ¬ FrameZeros Q e o D') ∧
      (ResolvedLine Q e o K L U' ∧ PowerSpace Q e o K t U' ∧ FrameZeros Q e o U') ∧
      ∀ S' j, ResolvedLine Q e o K L S' → PowerSpace Q e o K j S' →
        (SameRow Q j o ∧ SharedRay Q e o K L H' S') ∨
        (SameRow Q j e ∧ SharedRay Q e o K L F' S') ∨
        (SameRow Q j r ∧ (SharedRay Q e o K L A' S' ∨ SharedRay Q e o K L B' S')) ∨
        (SameRow Q j t ∧ (SharedRay Q e o K L D' S' ∨ SharedRay Q e o K L U' S')) := by
  obtain ⟨x,H',F',_,A',B',_,D',U',_,_,_,_,_,hh,hf,_,ha,hb,_,hd,hu,_,_,
    _,_,_,_,_,_,_,_,_,_,⟨nh,nf,na,zb,nd,zu⟩,cover⟩ := particle_orbit_cover w kc lp two three four
  have live : ∀ {j n S'}, (PowerSpace Q e o K j S' ∧ AxisWeight Q e o K L n S' ∧ S' x e) →
      ResolvedLine Q e o K L S' := fun {_ _ _} h =>
    particle_orbit_marked w kc lp h.1 ⟨x,e,h.2.2,am_one_live w⟩ h.2.1
  exact ⟨H',F',A',B',D',U',⟨live hh,hh.1,nh⟩,⟨live hf,hf.1,nf⟩,⟨live ha,ha.1,na⟩,
    ⟨live hb,hb.1,zb⟩,⟨live hd,hd.1,nd⟩,⟨live hu,hu.1,zu⟩,cover⟩


/-- Within one order the two possible zero patterns separate
    the remaining alternatives. A sign or an orientation of an
    axis is never needed to compare the two readings. -/
theorem particle_orbit_split (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (order : SectionOrder Q e o K j) :
    ∃ I' J', SectionSpan Q e o (fun _ => True) K I' ∧ SectionSpan Q e o (fun _ => True) K J' ∧
      ∀ S', ResolvedLine Q e o K L S' → PowerSpace Q e o K j S' →
        (¬ FrameZeros Q e o S' ∧ SharedRay Q e o K L I' S') ∨
        (FrameZeros Q e o S' ∧ SharedRay Q e o K L J' S') := by
  obtain ⟨H',F',A',B',D',U',hh,hf,ha,hb,hd,hu,cover⟩ := particle_orbit_six w kc lp two three four
  have oe := roc_next w ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  have er := roc_next w two
  have rt := roc_next w three
  have or' := ro_trans w oe er
  have ot := ro_trans w or' rt
  have et := ro_trans w er rt
  have bad : ∀ {a b}, ro_less Q e o a b → SameRow Q j a → SameRow Q j b → False :=
    fun {_ _} lt ja jb => ro_strict w lt (am_trans (am_rev ja) jb)
  have carry : ∀ {P' S'}, ResolvedLine Q e o K L P' → ResolvedLine Q e o K L S' →
      SharedRay Q e o K L P' S' → (FrameZeros Q e o P' ↔ FrameZeros Q e o S') :=
    fun {_ _} p s => particle_orbit_zeros w kc lp two three p.1 s.1
  rcases (particle_spectrum w kc two three).mp order with jo|je|jr|jt
  · refine ⟨H',H',hh.1.1,hh.1.1,?_⟩
    intro S' s power
    rcases cover S' j s power with ⟨_,hit⟩|⟨je,_⟩|⟨jr,_⟩|⟨jt,_⟩
    · exact .inl ⟨fun z => hh.2.2 ((carry hh.1 s hit).mpr z),hit⟩
    · exact (bad oe jo je).elim
    · exact (bad or' jo jr).elim
    exact (bad ot jo jt).elim
  · refine ⟨F',F',hf.1.1,hf.1.1,?_⟩
    intro S' s power
    rcases cover S' j s power with ⟨jo,_⟩|⟨_,hit⟩|⟨jr,_⟩|⟨jt,_⟩
    · exact (bad oe jo je).elim
    · exact .inl ⟨fun z => hf.2.2 ((carry hf.1 s hit).mpr z),hit⟩
    · exact (bad er je jr).elim
    exact (bad et je jt).elim
  · refine ⟨A',B',ha.1.1,hb.1.1,?_⟩
    intro S' s power
    rcases cover S' j s power with ⟨jo,_⟩|⟨je,_⟩|⟨_,hit|hit⟩|⟨jt,_⟩
    · exact (bad or' jo jr).elim
    · exact (bad er je jr).elim
    · exact .inl ⟨fun z => ha.2.2 ((carry ha.1 s hit).mpr z),hit⟩
    · exact .inr ⟨(carry hb.1 s hit).mp hb.2.2,hit⟩
    exact (bad rt jr jt).elim
  refine ⟨D',U',hd.1.1,hu.1.1,?_⟩
  intro S' s power
  rcases cover S' j s power with ⟨jo,_⟩|⟨je,_⟩|⟨jr,_⟩|⟨_,hit|hit⟩
  · exact (bad ot jo jt).elim
  · exact (bad et je jt).elim
  · exact (bad rt jr jt).elim
  · exact .inl ⟨fun z => hd.2.2 ((carry hd.1 s hit).mpr z),hit⟩
  exact .inr ⟨(carry hu.1 s hit).mp hu.2.2,hit⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleOrbitDistinct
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

/-- All fifteen comparisons of the six representatives fail.
    Separate unequal orders by their scaling laws. Within an
    order distinguish the existence of a perpendicular blank pair. -/
theorem particle_orbit_distinct (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k) :
    ∃ H' F' A' B' D' U',
      (ResolvedLine Q e o K L H' ∧ PowerSpace Q e o K o H' ∧ ¬ FrameZeros Q e o H') ∧
      (ResolvedLine Q e o K L F' ∧ PowerSpace Q e o K e F' ∧ ¬ FrameZeros Q e o F') ∧
      (ResolvedLine Q e o K L A' ∧ PowerSpace Q e o K r A' ∧ ¬ FrameZeros Q e o A') ∧
      (ResolvedLine Q e o K L B' ∧ PowerSpace Q e o K r B' ∧ FrameZeros Q e o B') ∧
      (ResolvedLine Q e o K L D' ∧ PowerSpace Q e o K t D' ∧ ¬ FrameZeros Q e o D') ∧
      (ResolvedLine Q e o K L U' ∧ PowerSpace Q e o K t U' ∧ FrameZeros Q e o U') ∧
      (¬ SharedRay Q e o K L H' F') ∧
      (¬ SharedRay Q e o K L H' A') ∧
      (¬ SharedRay Q e o K L H' B') ∧
      (¬ SharedRay Q e o K L H' D') ∧
      (¬ SharedRay Q e o K L H' U') ∧
      (¬ SharedRay Q e o K L F' A') ∧
      (¬ SharedRay Q e o K L F' B') ∧
      (¬ SharedRay Q e o K L F' D') ∧
      (¬ SharedRay Q e o K L F' U') ∧
      (¬ SharedRay Q e o K L A' B') ∧
      (¬ SharedRay Q e o K L A' D') ∧
      (¬ SharedRay Q e o K L A' U') ∧
      (¬ SharedRay Q e o K L B' D') ∧
      (¬ SharedRay Q e o K L B' U') ∧
      (¬ SharedRay Q e o K L D' U') ∧
      ∀ S' j, ResolvedLine Q e o K L S' → PowerSpace Q e o K j S' →
        (SameRow Q j o ∧ SharedRay Q e o K L H' S') ∨
        (SameRow Q j e ∧ SharedRay Q e o K L F' S') ∨
        (SameRow Q j r ∧ (SharedRay Q e o K L A' S' ∨ SharedRay Q e o K L B' S')) ∨
        (SameRow Q j t ∧ (SharedRay Q e o K L D' S' ∨ SharedRay Q e o K L U' S')) := by
  obtain ⟨H',F',A',B',D',U',hh,hf,ha,hb,hd,hu,cover⟩ := particle_orbit_six w kc lp two three four
  have apart : ∀ {i j I' J'}, ro_less Q e o i j → PowerSpace Q e o K i I' →
      ResolvedLine Q e o K L J' → PowerSpace Q e o K j J' → ¬ SharedRay Q e o K L I' J' := by
    intro i j I' J' lt pi live pj move
    obtain ⟨_,_,hit,nz⟩ := live.2.1
    have same := particle_orbit_power w kc lp two three pi pj.1 move
    exact ro_strict w lt (particle_order_separate w kc two three same pj hit nz)
  have mixed : ∀ {I' J'}, ResolvedLine Q e o K L I' → ResolvedLine Q e o K L J' →
      (¬ FrameZeros Q e o I') → FrameZeros Q e o J' → ¬ SharedRay Q e o K L I' J' :=
    fun {_ _} i j ni zj move => ni ((particle_orbit_zeros w kc lp two three i.1 j.1 move).mpr zj)
  have oe := roc_next w ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  have er := roc_next w two
  have rt := roc_next w three
  have or' := ro_trans w oe er
  have ot := ro_trans w or' rt
  have et := ro_trans w er rt
  exact ⟨H',F',A',B',D',U',hh,hf,ha,hb,hd,hu,
    apart oe hh.2.1 hf.1 hf.2.1,
    apart or' hh.2.1 ha.1 ha.2.1,
    apart or' hh.2.1 hb.1 hb.2.1,
    apart ot hh.2.1 hd.1 hd.2.1,
    apart ot hh.2.1 hu.1 hu.2.1,
    apart er hf.2.1 ha.1 ha.2.1,
    apart er hf.2.1 hb.1 hb.2.1,
    apart et hf.2.1 hd.1 hd.2.1,
    apart et hf.2.1 hu.1 hu.2.1,
    mixed ha.1 hb.1 ha.2.2 hb.2.2,
    apart rt ha.2.1 hd.1 hd.2.1,
    apart rt ha.2.1 hu.1 hu.2.1,
    apart rt hb.2.1 hd.1 hd.2.1,
    apart rt hb.2.1 hu.1 hu.2.1,
    mixed hd.1 hu.1 hd.2.2 hu.2.2,cover⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleOrbitClass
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

theorem particle_orbit_class (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (first : ResolvedLine Q e o K L F') (second : ResolvedLine Q e o K L G') :
    SharedRay Q e o K L F' G' ↔
      (∃ j, PowerSpace Q e o K j F' ∧ PowerSpace Q e o K j G') ∧
      (FrameZeros Q e o F' ↔ FrameZeros Q e o G') := by
  constructor
  · intro move
    obtain ⟨j,_,pf,_⟩ := particle_orbit_order w kc lp two three four first
    exact ⟨⟨j,pf,particle_orbit_power w kc lp two three pf second.1 move⟩,
      particle_orbit_zeros w kc lp two three first.1 second.1 move⟩
  rintro ⟨⟨j,pf,pg⟩,same⟩
  have order : SectionOrder Q e o K j := ⟨F',pf.1,first.2.1,pf.2⟩
  obtain ⟨I',J',si,sj,choose⟩ := particle_orbit_split w kc lp two three four order
  have via : ∀ {S'}, SectionSpan Q e o (fun _ => True) K S' →
      SharedRay Q e o K L S' F' → SharedRay Q e o K L S' G' → SharedRay Q e o K L F' G' :=
    fun {_} ss sf sg => particle_orbit_trans w kc two three first.1 ss second.1
      (particle_orbit_symm w kc two three ss first.1 sf) sg
  rcases choose F' first pf with ⟨nf,fi⟩|⟨zf,fj⟩
  · rcases choose G' second pg with ⟨_,gi⟩|⟨zg,_⟩
    · exact via si fi gi
    exact (nf (same.mpr zg)).elim
  rcases choose G' second pg with ⟨ng,_⟩|⟨_,gj⟩
  · exact (ng (same.mp zf)).elim
  exact via sj fj gj

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleOrbitAdditive
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P F' G' A' : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f r t : X}

/-- Test closure of the blank locus under the recovered addition. -/
def AdditiveZeros (Q : X → X → Prop) (o : X) (F' : X → X → Prop) : Prop :=
  ∀ x y z, F' x o → F' y o → IntrinsicSum Q x y z → F' z o


/-- The reverse motion carries sums back to sums. Its nonblank
    multiplier lets us recover the two blank readings there. -/
theorem particle_orbit_additive (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sg : SectionSpan Q e o (fun _ => True) K G')
    (move : SharedRay Q e o K L F' G') (closed : AdditiveZeros Q o F') :
    AdditiveZeros Q o G' := by
  obtain ⟨R',a,kr,_,live,gain⟩ := move
  have lift : ∀ x y, R' x y → G' y o → F' x o := by
    intro x y xy gy
    obtain ⟨u,fx⟩ := (particle_span w kc two three sf x).1
    exact particle_section_rows w kc sf fx
      (((am_zero w (gain x y u o xy fx gy)).mp am_refl).resolve_left live)
  intro u v p gu gv uv
  obtain ⟨x,xu⟩ := kr.onto u
  obtain ⟨y,yv⟩ := kr.onto v
  obtain ⟨z,zp⟩ := kr.onto p
  have xy : IntrinsicSum Q x y z :=
    (hs_action_linear w kc lp (hs_action_reverse kr)).2.2.1 xu yv zp uv
  have fz := closed x y z (lift x u xu gu) (lift y v yv gv) xy
  obtain ⟨b,gp⟩ := (particle_span w kc two three sg p).1
  exact particle_section_rows w kc sg gp ((am_zero w (gain z p o b zp fz gp)).mpr (.inr am_refl))


/-- A square has the same blank locus as its factor. Pairing against
    the unit takes a sum of two blank inputs to the blank row. -/
theorem particle_orbit_square (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sa : SectionSpan Q e o (fun _ => True) K A')
    (label : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (ff : SectionProduct Q e o F' F' A') : AdditiveZeros Q o A' := by
  have blank := particle_orbit_product_zero w kc two three sf sf sa ff
  have read : ∀ x, A' x o → ap_value Q e o x e o := by
    intro x ax
    rcases (blank x).mp ax with fx | fx
    · exact (label x o).mp fx
    exact (label x o).mp fx
  intro x y z ax ay xy
  have oo := ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1
  exact (blank z).mpr (.inl ((label z o).mpr (ap_add w (read x ax) (read y ay) xy oo)))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleOrbitOblique
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P F' G' A' B' : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f r t y u v : X}

/-- Two labels with unit mutual pairing cannot cover a perpendicular
    frame by their blank loci. A common blank label would be zero.
    In the mixed case one frame direction would span the other label. -/
theorem particle_oblique_frame (w : rw_marked Q e o f M D₀ P)
    (ey : ap_value Q e o e y e) (basis : PlaneFrame Q e o e u v)
    (left : ap_value Q e o u e o ∨ ap_value Q e o u y o)
    (right : ap_value Q e o v e o ∨ ap_value Q e o v y o) : False := by
  have common : ∀ x, ap_value Q e o e x e → ap_value Q e o u x o → ap_value Q e o v x o → False := by
    intro x ex ux vx
    have xo := frame_separates w basis (ap_swap w ux am_star_zero) (ap_zero w u)
      (ap_swap w vx am_star_zero) (ap_zero w v)
    exact am_one_live w (ap_unique w (ap_compat w ex am_refl xo am_refl)
      (ap_swap w (ap_zero w e) am_star_zero))
  have mixed : ∀ a b, PlaneFrame Q e o e a b → ap_value Q e o a e o → ap_value Q e o b y o → False := by
    intro a b pair ae by'
    have na := fun ao => pair.1 ((ah_anisotropic w pair.2.1).mpr ao)
    have nb := fun bo => pair.1 ((ah_anisotropic w pair.2.2.1).mpr bo)
    obtain ⟨_,be⟩ := (particle_primitive_perp w na nb pair.2.2.2 e).mp ae
    exact am_one_live w (ap_unique w ey (ap_linear w by' be (am_zero_right w (ad_axis w be))))
  rcases left with ue|uy
  · rcases right with ve|vy
    · exact common e (ap_scalar w am_unit) ue ve
    exact mixed u v basis ue vy
  rcases right with ve|vy
  · exact mixed v u ⟨basis.1,basis.2.2.1,basis.2.1,ap_swap w basis.2.2.2 am_star_zero⟩ ve uy
  exact common y ey uy vy

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleProductTurn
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

/-- Does every simultaneous reversal with the two unit readings
    send the section to a proportional partner? The scalar can vary
    with the reversal. No order or gain is part of the question. -/
def KeepsPartnerLine (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (H' : X → X → Prop) : Prop :=
  ∀ R', ReverseReading K L R' → (∀ x y, R' x y → K x y e ∧ L x y e) →
    ∃ S' a, SectionSpan Q e o (fun _ => True) K S' ∧ PartnerRead Q e o R' H' S' ∧
      SectionRatio Q e o H' S' a


/-- Comparing a reversal with its quarter-turned version recovers a
    scalar response to the whole turn. Both multipliers are measured
    on the same section. -/
theorem particle_product_turn (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sh : SectionSpan Q e o (fun _ => True) K H')
    (live : ∃ x z, H' x z ∧ ¬ SameRow Q z o)
    (rev : ReverseReading K L R') (cells : ∀ x y, R' x y → K x y e ∧ L x y e)
    (other : ReverseReading K L Z')
    (rotate : ∀ x y, Z' x y ↔ ∃ z, R' x z ∧ am_mul Q e o i z y)
    (left : (∃ S' a, SectionSpan Q e o (fun _ => True) K S' ∧
      PartnerRead Q e o R' H' S' ∧ SectionRatio Q e o H' S' a))
    (right : (∃ S' a, SectionSpan Q e o (fun _ => True) K S' ∧
      PartnerRead Q e o Z' H' S' ∧ SectionRatio Q e o H' S' a)) :
    ∃ h, SectionGain Q e o H' i h := by
  obtain ⟨S',a,ss,hs,sa⟩ := left
  obtain ⟨T',b,st,ht,tb⟩ := right
  obtain ⟨u,d,tu,nd⟩ := particle_partner_live w kc two three other.1 st ht live
  obtain ⟨c,hu⟩ := (particle_span w kc two three sh u).1
  obtain ⟨g,su⟩ := (particle_span w kc two three ss u).1
  have bd := tb u c d hu tu
  have nb := fun bo => nd ((am_zero w bd).mpr (.inl bo))
  obtain ⟨h,hb⟩ := ap_divide w (ad_axis w bd) (ad_axis w (sa u c g hu su)) nb
  refine ⟨h,?_⟩
  intro x y z ix hx
  obtain ⟨p,q,pq,qx⟩ := particle_partner_onto w kc lp rev cells x
  have py := (rotate p y).mpr ⟨q,pq,am_move w ix am_refl (am_rev qx) am_refl⟩
  obtain ⟨k,hp⟩ := (particle_span w kc two three sh p).1
  obtain ⟨m,sx⟩ := (particle_span w kc two three ss x).1
  obtain ⟨n,ty⟩ := (particle_span w kc two three st y).1
  have km := hs p q k m pq hp (particle_partner_input w kc ss sx (am_rev qx))
  have mn := am_star_congr w km (ht p y k n py hp ty) am_refl
  obtain ⟨l,hy⟩ := (particle_span w kc two three sh y).1
  obtain ⟨v,hz,_⟩ := am_total w (ad_axis w hb) z
  have bv := particle_reassociate w (aq_comm w hb (ad_axis w bd)) hz (sa x z m hx sx)
  exact ⟨v,hz,particle_section_rows w kc sh hy ((am_cancel w nb (tb y l n hy ty) bv).mpr (am_rev mn))⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleProductAxis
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

/-- The endpoint readings of an arbitrary quadratic are its two
    pure coefficients. If both vanish, only the middle response
    remains. No factorization or prior scalar response is used. -/
theorem particle_product_axis (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (ph : PowerSpace Q e o K r H') (he : H' e o) (hf : H' f o) :
    AxisWeight Q e o K L e H' := by
  obtain ⟨a,b,c,_,_,_,fit⟩ := (particle_block_complete w kc two three ph.1).2.2.1 ph.2
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have east : BlockTwo Q e o f e e o o o :=
    ⟨e,o,e,o,o,o,⟨am_unit,am_null w,o,am_zero_left,(zero e).2⟩,
      ⟨am_one_left,am_one_left,am_zero_left,am_one_left,am_zero_left,am_one_left,am_zero_left⟩,am_refl⟩
  have north : BlockTwo Q e o f f o o e o :=
    ⟨o,e,o,o,o,e,⟨am_null w,am_unit,f,am_one_left,(zero f).1⟩,
      ⟨am_zero_left,am_zero_left,am_one_left,am_zero_left,am_one_left,am_zero_left,am_one_left⟩,am_refl⟩
  obtain ⟨x,hx,ax⟩ := fit e e o o o east
  obtain ⟨y,hy,cy⟩ := fit f o o e o north
  have sa : Blend Q e o e o o o a b c o a :=
    ⟨a,o,o,o,a,o,am_one_left,am_zero_left,am_zero_left,am_zero_left,(zero a).2,(zero o).1,(zero a).2⟩
  have sc : Blend Q e o o o e o a b c o c :=
    ⟨o,o,c,o,c,o,am_zero_left,am_zero_left,am_one_left,am_zero_left,(zero c).1,(zero o).1,(zero c).2⟩
  have ao := am_trans (particle_blend_same w sa ax) (particle_section_single w kc two three ph.1 hx he)
  have co := am_trans (particle_blend_same w sc cy) (particle_section_single w kc two three ph.1 hy hf)
  have chart := (particle_block_chart w (d:=o)).2.1 fit
  have ord : SectionOrder Q e o K r := (particle_spectrum w kc two three).mpr (.inr (.inr (.inl am_refl)))
  have one : SectionOrder Q e o K e := (particle_spectrum w kc two three).mpr (.inr (.inl am_refl))
  exact (particle_line_support w kc lp two three four ord ph chart one).mpr
    ⟨fun h => (h ao).elim,fun _ => am_refl,fun h => (h co).elim,fun h => (h am_refl).elim⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleProductPull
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

/-- Bring an observed blank frame to the original unit. The same
    motion can be used for every section vanishing on that frame. -/
theorem particle_product_pull (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (kr : TableAction K R') (lr : TableAction L R') (eu : R' e u) (fv : R' f v)
    (ph : PowerSpace Q e o K r H') (hu : H' u o) (hv : H' v o) :
    ∃ A', PowerSpace Q e o K r A' ∧ AxisWeight Q e o K L e A' ∧ SectionMove R' A' H' := by
  obtain ⟨A',pa,pull⟩ := particle_space_pull (particle_power_space w kc lp r) kr lr ph
  have ae := (pull e u o eu).mpr hu
  have af := (pull f v o fv).mpr hv
  exact ⟨A',pa,particle_product_axis w kc lp two three four pa ae af,
    fun {_ _} xy z => pull _ _ z xy⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleProductLabels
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

/-- Joint recovery is exactly one cross-reading at the two unit labels. -/
theorem particle_product_pair (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (uu : ap_value Q e o u u e) (vv : ap_value Q e o v v e)
    (first : ∀ x a, F' x a ↔ ap_value Q e o x u a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x v a) :
    PairResolution Q e o F' G' ↔ ap_value Q e o u v o := by
  constructor
  · intro pair
    obtain ⟨i,j,frame,left,right⟩ := (particle_resolution_labels w kc lp).mp pair
    exact ap_compat w frame.2.2.2 (particle_label_unique w left first)
      (particle_label_unique w right second) am_refl
  exact fun uv => (particle_resolution_labels w kc lp).mpr
    ⟨u,v,⟨am_one_live w,uu,vv,uv⟩,first,second⟩


/-- Two unit labels perpendicular to the same unit direction give
    proportional readings, including on the blank inputs. -/
theorem particle_product_phase (w : rw_marked Q e o f M D₀ P)
    (uu : ap_value Q e o u u e) (vv : ap_value Q e o v v e)
    (first : ∀ x a, F' x a ↔ ap_value Q e o x u a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x v a)
    (ii : ap_value Q e o i i e) (iu : ap_value Q e o i u o) (iv : ap_value Q e o i v o) :
    ∃ a, SectionRatio Q e o F' G' a := by
  obtain ⟨h,_,scale⟩ := frame_phase w ⟨am_one_live w,ii,uu,iu⟩ ⟨am_one_live w,ii,vv,iv⟩
  obtain ⟨a,axis,star,_⟩ := am_star_total w (ad_axis w scale)
  refine ⟨a,?_⟩
  intro x b c fb gc
  obtain ⟨d,bd,_⟩ := am_total w axis b
  exact am_move w bd am_refl am_refl
    (ap_unique w (aq_second w ((first x b).mp fb) star scale bd) ((second x c).mp gc))


theorem particle_product_nonzero (w : rw_marked Q e o f M D₀ P)
    (vv : ap_value Q e o v v e)
    (first : ∀ x a, F' x a ↔ ap_value Q e o x u a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x v a)
    (ratio : SectionRatio Q e o F' G' a) : ¬ SameRow Q a o := by
  obtain ⟨z,vz,_⟩ := ap_total w v u
  have prod := ratio v z e ((first v z).mpr vz) ((second v e).mpr vv)
  exact fun ao => am_one_live w ((am_zero w prod).mpr (.inl ao))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleProductFrame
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

/-- In a perpendicular blank pair, each factor must vanish on one
    direction. The other direction then determines its label line. -/
theorem particle_product_frame (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (uu : ap_value Q e o u u e) (vv : ap_value Q e o v v e)
    (first : ∀ x a, F' x a ↔ ap_value Q e o x u a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x v a)
    (blank : ∀ x, H' x o ↔ F' x o ∨ G' x o) :
    FrameZeros Q e o H' ↔ PairResolution Q e o F' G' := by
  have test := particle_product_pair w kc lp uu vv first second
  constructor
  · rintro ⟨i,j,frame,hi,hj⟩
    have common : ∀ x, ap_value Q e o x x e → ap_value Q e o i x o →
        ap_value Q e o j x o → False := by
      intro x xx ix jx
      have xo := frame_separates w frame (ap_swap w ix am_star_zero) (ap_zero w i)
        (ap_swap w jx am_star_zero) (ap_zero w j)
      exact am_one_live w ((ah_anisotropic w xx).mpr xo)
    have cross : ∀ x y, PlaneFrame Q e o e x y → ap_value Q e o x u o →
        ap_value Q e o y v o → ap_value Q e o u v o := by
      intro x y basis xu yv
      obtain ⟨a,_,yu⟩ := frame_phase w basis ⟨am_one_live w,basis.2.1,uu,xu⟩
      exact ap_linear w yv yu (am_zero_right w (ad_axis w yu))
    apply test.mpr
    rcases (blank i).mp hi with fi|gi
    · rcases (blank j).mp hj with fj|gj
      · exact (common u uu ((first i o).mp fi) ((first j o).mp fj)).elim
      exact cross i j frame ((first i o).mp fi) ((second j o).mp gj)
    rcases (blank j).mp hj with fj|gj
    · exact cross j i ⟨frame.1,frame.2.2.1,frame.2.1,ap_swap w frame.2.2.2 am_star_zero⟩
        ((first j o).mp fj) ((second i o).mp gi)
    exact (common v vv ((second i o).mp gi) ((second j o).mp gj)).elim
  intro pair
  have uv := test.mp pair
  exact ⟨u,v,⟨am_one_live w,uu,vv,uv⟩,(blank u).mpr (.inr ((second u o).mpr uv)),
    (blank v).mpr (.inl ((first v o).mpr (ap_swap w uv am_star_zero)))⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleProductThermal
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

/-- Two equal thermal reports adding to the quadratic order give
    precisely the shared orbit selected by perpendicular zeros. -/
theorem particle_product_thermal (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (ph : PowerSpace Q e o K r H') (live : ∃ x z, H' x z ∧ ¬ SameRow Q z o) :
    FrameZeros Q e o H' ↔ ∃ n S', rc_count Q e o n ∧ ShellProjection Q e o r n ∧ IntrinsicSum Q n n r ∧
        PowerSpace Q e o K r S' ∧ (∃ x z, S' x z ∧ ¬ SameRow Q z o) ∧
        AxisWeight Q e o K L n S' ∧ SharedRay Q e o K L S' H' := by
  have order : SectionOrder Q e o K r := ⟨H',ph.1,live,ph.2⟩
  have one : SectionOrder Q e o K e := (particle_spectrum w kc two three).mpr (.inr (.inl am_refl))
  constructor
  · rintro ⟨u,v,frame,hu,hv⟩
    obtain ⟨R',kr,lr,eu,fv⟩ := frame_action w kc lp (particle_primitive_basis w) frame
    obtain ⟨S',ps,ws,move⟩ := particle_product_pull w kc lp two three four kr lr eu fv ph hu hv
    obtain ⟨y,z,hy,nz⟩ := live
    obtain ⟨x,xy⟩ := kr.onto y
    have ls : ∃ p q, S' p q ∧ ¬ SameRow Q q o := ⟨x,z,(move xy z).mpr hy,nz⟩
    have report := (particle_line_reports w kc lp two three four order e).mpr ⟨one,S',ps,ls,ws⟩
    exact ⟨e,S',report.1,report.2,two,ps,ls,ws,particle_orbit_motion w kc two three ph.1 kr lr move⟩
  rintro ⟨n,S',_,_,nn,ps,ls,weight,move⟩
  have ws : AxisWeight Q e o K L e S' := by
    intro R' kr lr fix a phase
    obtain ⟨b,pow,gain⟩ := weight R' kr lr fix a phase
    exact ⟨b,rpow_move w pow am_refl (ri_half_unique w nn two am_refl) am_refl,gain⟩
  obtain ⟨x,F',G',pair,first,second,fx,gx,pf,wf,pg,wg⟩ := particle_line_basis w kc lp two three
  obtain ⟨_,B',_,_,_,_,_,_,sb,_,_,_,_,_,_,fg,_⟩ := particle_line_products w kc two three first second
  have oe := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  obtain ⟨pb,wb⟩ := particle_line_add w kc two three pf pg sb fg wf wg two oe
  have bx := particle_line_unit_product w kc two three sb fg fx gx
  obtain ⟨a,ratio,_⟩ := particle_line_ratio w kc lp two three four order pb ps
    ⟨x,e,bx,am_one_live w⟩ one wb ws
  have bs := particle_orbit_ratio w kc lp two three sb ps.1 ls ratio
  have blank := particle_orbit_product_zero w kc two three pf.1 pg.1 sb fg
  have base := particle_primitive_basis w
  have zb := (particle_product_frame w kc lp base.2.1 base.2.2.1 first second blank).mpr pair
  have zs := (particle_orbit_zeros w kc lp two three sb ps.1 bs).mp zb
  exact (particle_orbit_zeros w kc lp two three ps.1 ph.1 move).mp zs

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleProductSame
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

/-- Two quadratic readings vanishing on the same frame are proportional
    as entire sections. No motion remains in the comparison. -/
theorem particle_product_same (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (frame : PlaneFrame Q e o e u v) (ph : PowerSpace Q e o K r H')
    (live : ∃ x z, H' x z ∧ ¬ SameRow Q z o) (hu : H' u o) (hv : H' v o)
    (ps : PowerSpace Q e o K r S') (su : S' u o) (sv : S' v o) :
    ∃ a, SectionRatio Q e o H' S' a ∧ ∀ b, SectionRatio Q e o H' S' b → SameRow Q b a := by
  obtain ⟨R',kr,lr,eu,fv⟩ := frame_action w kc lp (particle_primitive_basis w) frame
  obtain ⟨A',pa,wa,ah⟩ := particle_product_pull w kc lp two three four kr lr eu fv ph hu hv
  obtain ⟨B',pb,wb,bs⟩ := particle_product_pull w kc lp two three four kr lr eu fv ps su sv
  obtain ⟨y,z,hy,nz⟩ := live
  obtain ⟨x,xy⟩ := kr.onto y
  have la : ∃ p q, A' p q ∧ ¬ SameRow Q q o := ⟨x,z,(ah xy z).mpr hy,nz⟩
  have ord : SectionOrder Q e o K r := ⟨A',pa.1,la,pa.2⟩
  have one : SectionOrder Q e o K e := (particle_spectrum w kc two three).mpr (.inr (.inl am_refl))
  obtain ⟨a,ab,unique⟩ := particle_line_ratio w kc lp two three four ord pa pb la one wa wb
  refine ⟨a,?_,?_⟩
  · intro j m n hj sj
    obtain ⟨i,ij⟩ := kr.onto j
    exact ab i m n ((ah ij m).mpr hj) ((bs ij n).mpr sj)
  intro b ratio
  apply unique b
  intro i m n ai bi
  obtain ⟨j,ij⟩ := kr.total i
  exact ratio j m n ((ah ij m).mp ai) ((bs ij n).mp bi)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleProductAdditive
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

/-- The union of the two blank directions is closed under addition
    exactly when the readings lie on one scalar line. -/
theorem particle_product_additive (w : rw_marked Q e o f M D₀ P)
    (uu : ap_value Q e o u u e) (vv : ap_value Q e o v v e)
    (first : ∀ x a, F' x a ↔ ap_value Q e o x u a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x v a)
    (blank : ∀ x, H' x o ↔ F' x o ∨ G' x o) :
    AdditiveZeros Q o H' ↔ ∃ a, SectionRatio Q e o F' G' a := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  constructor
  · intro closed
    obtain ⟨i,ui,_⟩ := frame_complete w uu (am_one_live w)
    obtain ⟨j,vj,_⟩ := frame_complete w vv (am_one_live w)
    have iu := ap_swap w ui.2.2.2 am_star_zero
    have jv := ap_swap w vj.2.2.2 am_star_zero
    obtain ⟨z,iz⟩ := (an_group w).reversible.toProbeSum.total i j
    have hz := closed i j z ((blank i).mpr (.inl ((first i o).mpr iu)))
      ((blank j).mpr (.inr ((second j o).mpr jv))) iz
    rcases (blank z).mp hz with fz|gz
    · obtain ⟨a,ju,_⟩ := ap_total w j u
      have ao := ap_unique w (ap_add w iu ju iz (zero a).1) ((first z o).mp fz)
      exact particle_product_phase w uu vv first second vj.2.2.1
        (ap_compat w ju am_refl am_refl ao) jv
    obtain ⟨b,iv,_⟩ := ap_total w i v
    have bo := ap_unique w (ap_add w iv jv iz (zero b).2) ((second z o).mp gz)
    exact particle_product_phase w uu vv first second ui.2.2.1 iu
      (ap_compat w iv am_refl am_refl bo)
  rintro ⟨a,ratio⟩
  have na := particle_product_nonzero w vv first second ratio
  have read : ∀ x, H' x o → ap_value Q e o x u o := by
    intro x hx
    rcases (blank x).mp hx with fx|gx
    · exact (first x o).mp fx
    obtain ⟨b,xu,_⟩ := ap_total w x u
    have bo := ((am_zero w (ratio x b o ((first x b).mpr xu) gx)).mp am_refl).resolve_left na
    exact ap_compat w xu am_refl am_refl bo
  intro x y z hx hy xy
  exact (blank z).mpr (.inl ((first z o).mpr (ap_add w (read x hx) (read y hy) xy (zero o).1)))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleProductLive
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

/-- The product is live even if it vanishes at both labels. In that
    case the two labels are perpendicular, and their sum reads one. -/
theorem particle_product_live (w : rw_marked Q e o f M D₀ P)
    (uu : ap_value Q e o u u e) (vv : ap_value Q e o v v e)
    (first : ∀ x a, F' x a ↔ ap_value Q e o x u a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x v a)
    (blank : ∀ x, H' x o ↔ F' x o ∨ G' x o) (total : ∀ x, ∃ a, H' x a)
    (rows : ∀ x a, H' x a → SameRow Q a o → H' x o) :
    ∃ x z, H' x z ∧ ¬ SameRow Q z o := by
  have test : ∀ x a b, ap_value Q e o x u a → ap_value Q e o x v b →
      ¬ SameRow Q a o → ¬ SameRow Q b o → ∃ z, H' x z ∧ ¬ SameRow Q z o := by
    intro x a b xu xv na nb
    obtain ⟨z,hz⟩ := total x
    refine ⟨z,hz,?_⟩
    intro zo
    rcases (blank x).mp (rows x z hz zo) with fx|gx
    · exact na (ap_unique w xu ((first x o).mp fx))
    exact nb (ap_unique w xv ((second x o).mp gx))
  obtain ⟨a,ua,_⟩ := ap_total w u v
  rcases ro_cases w a with ao|na
  · have uv := ap_compat w ua am_refl am_refl ao
    have vu := ap_swap w uv am_star_zero
    obtain ⟨x,sum⟩ := (an_group w).reversible.toProbeSum.total u v
    have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w) e
    exact ⟨x,test x e e (ap_add w uu vu sum zero.2) (ap_add w uv vv sum zero.1)
      (am_one_live w) (am_one_live w)⟩
  exact ⟨u,test u e a uu ua (am_one_live w) na⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleProductCommon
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

/-- A common direction of scalar response passes through the
    pointwise product. The two multipliers may differ. -/
theorem particle_product_common (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (uu : ap_value Q e o u u e) (vv : ap_value Q e o v v e)
    (first : ∀ x a, F' x a ↔ ap_value Q e o x u a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x v a)
    (ph : PowerSpace Q e o K r H') (prod : SectionProduct Q e o F' G' H')
    (joint : ∃ i, ap_value Q e o i i e ∧ LineAt Q e o K L i F' ∧ LineAt Q e o K L i G') :
    ResolvedLine Q e o K L H' := by
  have pf := (particle_primitive_label w kc two three).mpr ⟨u,first⟩
  have pg := (particle_primitive_label w kc two three).mpr ⟨v,second⟩
  have blank := particle_orbit_product_zero w kc two three pf.1 pg.1 ph.1 prod
  have live := particle_product_live w uu vv first second blank
    (fun x => (particle_span w kc two three ph.1 x).1)
    (fun _ _ hx => particle_section_rows w kc ph.1 hx)
  obtain ⟨i,ii,left,right⟩ := joint
  obtain ⟨s,turn⟩ := turn_exists w
  obtain ⟨l,_,pow,_⟩ := rpow_total w (turn_axis w turn) (rc_succ (count_one w) two)
  refine ⟨ph.1,live,⟨s,l,turn,particle_power_gain w ph.2 pow⟩,i,ii,?_⟩
  intro R' kr lr fix
  obtain ⟨a,fa⟩ := left R' kr lr fix
  obtain ⟨b,gb⟩ := right R' kr lr fix
  obtain ⟨z,uz⟩ := kr.total u
  obtain ⟨p,fz⟩ := (particle_span w kc two three pf.1 z).1
  obtain ⟨c,ab,_⟩ := am_total w (ad_axis w (fa u z e p uz ((first u e).mpr uu) fz)) b
  refine ⟨c,?_⟩
  intro x y m n xy hm hn
  obtain ⟨d,fx⟩ := (particle_span w kc two three pf.1 x).1
  obtain ⟨g,gx⟩ := (particle_span w kc two three pg.1 x).1
  obtain ⟨h,fy⟩ := (particle_span w kc two three pf.1 y).1
  obtain ⟨j,gy⟩ := (particle_span w kc two three pg.1 y).1
  exact aq_quad w (fa x y d h xy fx fy) (gb x y g j xy gx gy)
    ab (prod x d g m fx gx hm) (prod y h j n fy gy hn)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleProductMotion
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

/-- Fixing the first label makes both readings scalar when they
    coincide up to scale or recover the full pairing together. -/
theorem particle_product_motion (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (uu : ap_value Q e o u u e) (vv : ap_value Q e o v v e)
    (first : ∀ x a, F' x a ↔ ap_value Q e o x u a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x v a)
    (alt : (∃ a, SectionRatio Q e o F' G' a) ∨ PairResolution Q e o F' G') :
    LineAt Q e o K L u F' ∧ LineAt Q e o K L u G' := by
  have keep : ∀ {R'}, TableAction K R' → R' u u →
      ∀ {x y a}, R' x y → F' x a → F' y a := by
    intro R' kr fix x y a xy fa
    exact (first y a).mpr ((particle_primitive_move w kc lp kr fix x y xy a).mp ((first x a).mp fa))
  constructor
  · intro R' kr _ fix
    refine ⟨e,?_⟩
    intro x y a b xy fa fb
    have same := ap_unique w ((first y a).mp (keep kr fix xy fa)) ((first y b).mp fb)
    exact am_move w am_one_left am_refl am_refl same
  intro R' kr _ fix
  rcases alt with ⟨a,ratio⟩|pair
  · refine ⟨e,?_⟩
    intro x y p q xy gp gq
    obtain ⟨b,xu,_⟩ := ap_total w x u
    have fb := (first x b).mpr xu
    have pq := am_congr w (ratio x b p fb gp) (ratio y b q (keep kr fix xy fb) gq) am_refl am_refl
    exact am_move w am_one_left am_refl am_refl pq
  obtain ⟨j,vj⟩ := kr.total v
  have uv := (particle_product_pair w kc lp uu vv first second).mp pair
  have toJ := particle_primitive_move w kc lp kr vj
  have jj := (toJ v j vj e).mp vv
  have uj := (toJ u u fix o).mp uv
  obtain ⟨a,ratio⟩ := particle_product_phase w (F':=fun x z => ap_value Q e o x j z)
    jj vv (fun _ _ => Iff.rfl) second uu uj uv
  exact ⟨a,fun x y p q xy gp gq => ratio y p q ((toJ x y xy p).mp ((second x p).mp gp)) gq⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleProductSplit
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

/-- A resolved quadratic either vanishes on a perpendicular frame or
    comes by shared motion from a square. The latter transports closure
    of the blank readings under addition. No factorization is assumed. -/
theorem particle_product_split (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (ph : PowerSpace Q e o K r H') (hit : ResolvedLine Q e o K L H') :
    AdditiveZeros Q o H' ∨ FrameZeros Q e o H' := by
  obtain ⟨_,_,_,_,split⟩ := particle_orbit_split w kc lp two three four
    (show SectionOrder Q e o K r from ⟨H',ph.1,hit.2.1,ph.2⟩)
  rcases split H' hit ph with ⟨neg,_⟩|⟨frame,_⟩
  · obtain ⟨x,F',G',pair,first,second,fx,_,pf,wf,_,_⟩ := particle_line_basis w kc lp two three
    obtain ⟨A',_,_,_,_,_,_,sa,_,_,_,_,_,_,ff,_⟩ := particle_line_products w kc two three first second
    have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
    obtain ⟨pa,wa⟩ := particle_line_add w kc two three pf pf sa ff wf wf two (zero o).1
    have ax := particle_line_unit_product w kc two three sa ff fx fx
    have marked := particle_orbit_marked w kc lp pa ⟨x,e,ax,am_one_live w⟩ wa
    have no : ¬ FrameZeros Q e o A' := by
      have blank : ∀ y, A' y o → F' y o := by
        intro y ay
        exact ((particle_orbit_product_zero w kc two three pf.1 pf.1 sa ff y).mp ay).elim
          (fun fy => fy) (fun fy => fy)
      rintro ⟨u,v,basis,au,av⟩
      exact particle_orbit_axis w pair ⟨u,v,basis,blank u au,blank v av⟩
    have move := (particle_orbit_class w kc lp two three four marked hit).mpr
      ⟨⟨r,pa,ph⟩,fun z => (no z).elim,fun z => (neg z).elim⟩
    exact .inl (particle_orbit_additive w kc lp two three sa ph.1 move
      (particle_orbit_square w kc two three pf.1 sa first ff))
  exact .inr frame

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleProductClass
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

/-- The two factors can be tested before or after multiplication.
    The common direction is recovered even if the product originally
    reported its scalar responses at a different direction. -/
theorem particle_product_class (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (uu : ap_value Q e o u u e) (vv : ap_value Q e o v v e)
    (first : ∀ x a, F' x a ↔ ap_value Q e o x u a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x v a)
    (ph : PowerSpace Q e o K r H') (prod : SectionProduct Q e o F' G' H') :
    (∃ x z, H' x z ∧ ¬ SameRow Q z o) ∧
      (AdditiveZeros Q o H' ↔ ∃ a, SectionRatio Q e o F' G' a) ∧
      (FrameZeros Q e o H' ↔ PairResolution Q e o F' G') ∧
      (PairResolution Q e o F' G' → ¬ ∃ a, SectionRatio Q e o F' G' a) ∧
      (ResolvedLine Q e o K L H' ↔ (∃ a, SectionRatio Q e o F' G' a) ∨ PairResolution Q e o F' G') ∧
      (ResolvedLine Q e o K L H' ↔
        ∃ i, ap_value Q e o i i e ∧ LineAt Q e o K L i F' ∧ LineAt Q e o K L i G') := by
  have pf := (particle_primitive_label w kc two three).mpr ⟨u,first⟩
  have pg := (particle_primitive_label w kc two three).mpr ⟨v,second⟩
  have blank := particle_orbit_product_zero w kc two three pf.1 pg.1 ph.1 prod
  have live := particle_product_live w uu vv first second blank
    (fun x => (particle_span w kc two three ph.1 x).1)
    (fun _ _ hx => particle_section_rows w kc ph.1 hx)
  have add := particle_product_additive w uu vv first second blank
  have frame := particle_product_frame w kc lp uu vv first second blank
  have apart : PairResolution Q e o F' G' → ¬ ∃ a, SectionRatio Q e o F' G' a := by
    rintro pair ⟨a,ratio⟩
    have vu := ap_swap w ((particle_product_pair w kc lp uu vv first second).mp pair) am_star_zero
    exact am_one_live w ((am_zero w (ratio v o e ((first v o).mpr vu)
      ((second v e).mpr vv))).mpr (.inr am_refl))
  have forward : ResolvedLine Q e o K L H' →
      (∃ a, SectionRatio Q e o F' G' a) ∨ PairResolution Q e o F' G' := by
    intro hit
    rcases particle_product_split w kc lp two three four ph hit with ha|hf
    · exact .inl (add.mp ha)
    exact .inr (frame.mp hf)
  have back := particle_product_common (L:=L) w kc two three uu vv first second ph prod
  have lift := particle_product_motion w kc lp uu vv first second
  exact ⟨live,add,frame,apart,⟨forward,fun alt => back ⟨u,uu,lift alt⟩⟩,
    ⟨fun hit => ⟨u,uu,lift (forward hit)⟩,back⟩⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleProductMake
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

/-- Two arbitrary first-order readings multiply inside the compact span.
    In recovered frame coordinates the middle coefficient receives both
    cross terms. The calculation includes blank and proportional inputs. -/
theorem particle_product_make (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pf : PowerSpace Q e o K e F') (pg : PowerSpace Q e o K e G') :
    ∃ H', PowerSpace Q e o K r H' ∧ SectionProduct Q e o F' G' H' := by
  obtain ⟨y,fy⟩ := (particle_primitive_label w kc two three).mp pf
  obtain ⟨z,gz⟩ := (particle_primitive_label w kc two three).mp pg
  obtain ⟨u,v,ru,rv,first⟩ := particle_frame_pair w y
  obtain ⟨p,q,rp,rq,second⟩ := particle_frame_pair w z
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨I,up,_⟩ := am_total w ru p
  obtain ⟨U,uq,_⟩ := am_total w ru q
  obtain ⟨V,vp,_⟩ := am_total w rv p
  obtain ⟨N,vq,_⟩ := am_total w rv q
  obtain ⟨J,uv⟩ := add U V
  have rj := an_sum_axis w (am_closed w uq rq) (am_closed w vp rp) uv
  obtain ⟨H',sh,ph,fit⟩ := (particle_block_realize w kc two three).2.1 I J N
    (am_closed w up rp) rj (am_closed w vq rq)
  refine ⟨H',⟨sh,ph⟩,?_⟩
  intro x i j k fi gj hk
  obtain ⟨a,b,point⟩ := particle_frame_at w x
  obtain ⟨A,B,C,D,E,F,G,terms⟩ := particle_plane_terms w point.1 point.2.1
  obtain ⟨h,hh,read⟩ := fit x A B C o ⟨a,b,D,E,F,G,point,terms,am_refl⟩
  obtain ⟨aa,ab,bb,_⟩ := terms
  obtain ⟨m,au,_⟩ := am_total w point.1 u
  obtain ⟨n,bv,_⟩ := am_total w point.2.1 v
  obtain ⟨s,mn⟩ := add m n
  obtain ⟨l,ap,_⟩ := am_total w point.1 p
  obtain ⟨d,bq,_⟩ := am_total w point.2.1 q
  obtain ⟨g,ld⟩ := add l d
  have fs := first x a b m n s point au bv mn
  have gg := second x a b l d g point ap bq ld
  obtain ⟨Z,sg,_⟩ := am_total w fs.1 g
  obtain ⟨X₁,ai,_⟩ := am_total w (am_closed w aa point.1) I
  obtain ⟨X₂,bu,_⟩ := am_total w (am_closed w ab point.2.1) U
  obtain ⟨Y₂,bv',_⟩ := am_total w (ad_axis w bu) V
  obtain ⟨X₃,cn,_⟩ := am_total w (am_closed w bb point.2.1) N
  obtain ⟨Y,cross⟩ := add X₂ Y₂
  obtain ⟨W,front⟩ := add X₁ Y
  obtain ⟨R,ends⟩ := add X₁ X₃
  have full := az_expand w mn ld sg (aq_quad w aa up au ap ai)
    (aq_quad w ab uq au bq bu) (aq_quad w (aq_comm w ab point.2.1) vp bv ap bv')
    (aq_quad w bb vq bv bq cn) cross front
  have back := an_swap w (az_rotate w (an_swap w front) ends full)
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have summed : Blend Q e o A B C o I J N o Z :=
    ⟨X₁,Y,X₃,o,R,Y,ai,particle_merge w uv bu bv' cross,cn,am_zero_left,ends,(zero Y).2,back⟩
  exact am_move w sg (ap_unique w fs ((fy x i).mp fi)) (ap_unique w gg ((gz x j).mp gj))
    (am_trans (particle_blend_same w summed read) (particle_section_single w kc two three sh hh hk))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleProductRecover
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

/-- Factorization is a conclusion. Any live quadratic with a blank
    frame must be a single multiple of the product of a pair which
    recovers the entire comparison. -/
theorem particle_product_recover (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (ph : PowerSpace Q e o K r H') (live : ∃ x z, H' x z ∧ ¬ SameRow Q z o) :
    FrameZeros Q e o H' ↔ ∃ F' G' T' a, PairResolution Q e o F' G' ∧ PowerSpace Q e o K r T' ∧
        SectionProduct Q e o F' G' T' ∧ ¬ SameRow Q a o ∧ SectionRatio Q e o T' H' a := by
  constructor
  · rintro ⟨u,v,frame,hu,hv⟩
    let F' := fun x a => ap_value Q e o x u a
    let G' := fun x a => ap_value Q e o x v a
    have first : ∀ x a, F' x a ↔ ap_value Q e o x u a := fun _ _ => Iff.rfl
    have second : ∀ x a, G' x a ↔ ap_value Q e o x v a := fun _ _ => Iff.rfl
    have pair := (particle_resolution_labels w kc lp).mpr ⟨u,v,frame,first,second⟩
    have pf := (particle_primitive_label w kc two three).mpr ⟨u,first⟩
    have pg := (particle_primitive_label w kc two three).mpr ⟨v,second⟩
    obtain ⟨T',pt,prod⟩ := particle_product_make w kc two three pf pg
    have blank := particle_orbit_product_zero w kc two three pf.1 pg.1 pt.1 prod
    have tu := (blank u).mpr (.inr ((second u o).mpr frame.2.2.2))
    have tv := (blank v).mpr (.inl ((first v o).mpr (ap_swap w frame.2.2.2 am_star_zero)))
    have lt := (particle_product_class w kc lp two three four frame.2.1 frame.2.2.1
      first second pt prod).1
    obtain ⟨a,ratio,_⟩ := particle_product_same w kc lp two three four frame pt lt tu tv ph hu hv
    obtain ⟨x,z,hx,nz⟩ := live
    obtain ⟨b,tx⟩ := (particle_span w kc two three pt.1 x).1
    exact ⟨F',G',T',a,pair,pt,prod,fun ao => nz ((am_zero w (ratio x b z tx hx)).mpr (.inl ao)),ratio⟩
  rintro ⟨F',G',T',a,pair,pt,prod,_,ratio⟩
  obtain ⟨u,v,frame,first,second⟩ := (particle_resolution_labels w kc lp).mp pair
  have tests := particle_product_class w kc lp two three four frame.2.1 frame.2.2.1 first second pt prod
  have th := particle_orbit_ratio w kc lp two three pt.1 ph.1 live ratio
  exact (particle_orbit_zeros w kc lp two three pt.1 ph.1 th).mp (tests.2.2.1.mpr pair)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleProductDual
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

/-- If the first label reads zero, its reversed image also reads
    zero on the partner. Homogeneity extends this to every unit label
    perpendicular to the first one, independently of phase. -/
theorem particle_product_dual (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (rev : ReverseReading K L R') (cells : ∀ x y, R' x y → K x y e ∧ L x y e)
    (ps : PowerSpace Q e o K r S') (partner : PartnerRead Q e o R' H' S')
    (frame : PlaneFrame Q e o e u v) (hu : H' u o) : S' v o := by
  obtain ⟨p,up⟩ := rev.1 u
  have other := particle_reverse_frame w kc lp rev cells frame.2.1 up
  obtain ⟨a,_,pv⟩ := frame_phase w other frame
  obtain ⟨b,sp⟩ := (particle_span w kc two three ps.1 p).1
  have bo := (aq_star_zero w (partner u p o b up hu sp)).mpr am_refl
  obtain ⟨_,_,_,scale,sv⟩ := ps.2 a p v b pv sp
  exact particle_section_rows w kc ps.1 sv ((am_zero w scale).mpr (.inr bo))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleProductReverse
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

/-- For a live quadratic with one blank unit reading, invariance
    of its scalar line under one partner reversal already forces a
    perpendicular blank frame. Conversely such a frame works for
    every allowed reversal. No factorization is supplied. -/
theorem particle_product_reverse (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (ph : PowerSpace Q e o K r H') (live : ∃ x z, H' x z ∧ ¬ SameRow Q z o)
    (rev : ReverseReading K L R') (cells : ∀ x y, R' x y → K x y e ∧ L x y e)
    (ss : SectionSpan Q e o (fun _ => True) K S') (partner : PartnerRead Q e o R' H' S') :
    (FrameZeros Q e o H' ↔
        (∃ u, ap_value Q e o u u e ∧ H' u o) ∧ ∃ a, SectionRatio Q e o H' S' a) ∧
      (∀ a, SectionRatio Q e o H' S' a → NormAt Q e o a e ∧
        ∀ b, SectionRatio Q e o H' S' b → SameRow Q b a) := by
  have order : SectionOrder Q e o K r := ⟨H',ph.1,live,ph.2⟩
  have ps := particle_partner_preserve w kc lp two three rev cells order ph ss partner
  have norm : ∀ a, SectionRatio Q e o H' S' a → NormAt Q e o a e := by
    intro a scale
    obtain ⟨g,neg,_⟩ := (an_group w).inverse e
    have pow := (particle_partner_sign w kc two three neg order).1.mpr (.inr am_refl)
    obtain ⟨T',st,back⟩ := particle_partner_span w kc lp rev ss
    have twice := particle_partner_double w kc lp two three rev cells neg pow ph ss partner st back
    exact particle_partner_ratio w kc two three rev.1 ph.1 ss st partner back live scale twice
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ⟨u,v,frame,hu,hv⟩
    have swap : PlaneFrame Q e o e v u :=
      ⟨frame.1,frame.2.2.1,frame.2.1,ap_swap w frame.2.2.2 am_star_zero⟩
    have sv := particle_product_dual w kc lp two three rev cells ps partner frame hu
    have su := particle_product_dual w kc lp two three rev cells ps partner swap hv
    obtain ⟨a,ratio,_⟩ := particle_product_same w kc lp two three four frame ph live hu hv ps su sv
    exact ⟨⟨u,frame.2.1,hu⟩,a,ratio⟩
  · rintro ⟨⟨u,uu,hu⟩,a,ratio⟩
    obtain ⟨v,uv⟩ := rev.1 u
    have frame := particle_reverse_frame w kc lp rev cells uu uv
    have sv := particle_product_dual w kc lp two three rev cells ps partner frame hu
    obtain ⟨_,_,prod⟩ := norm a ratio
    have na := fun ao => am_one_live w ((am_zero w prod).mpr (.inl ao))
    obtain ⟨b,hv⟩ := (particle_span w kc two three ph.1 v).1
    have bo := ((am_zero w (ratio v b o hv sv)).mp am_refl).resolve_left na
    exact ⟨u,v,frame,hu,particle_section_rows w kc ph.1 hv bo⟩
  intro a scale
  refine ⟨norm a scale,?_⟩
  intro b other
  obtain ⟨x,z,hx,nz⟩ := live
  obtain ⟨y,sx⟩ := (particle_span w kc two three ss x).1
  exact particle_action_cancel w nz (other x z y hx sx) (scale x z y hx sx)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleProductRoot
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

/-- Normalize a quadratic by its nonblank leading coefficient.
    If u c = a, p c = b and h + h = p, take a recovered square
    root d of h² − u. At s + h = d the full reading vanishes. -/
theorem particle_product_root (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (ra : Aligned Q e a) (rb : Aligned Q e b)
    (rc : Aligned Q e c) (nc : ¬ SameRow Q c o) :
    ∃ s, Aligned Q e s ∧ RayValue Q e o s a b c o o := by
  have group := an_group w
  have zero := group.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨u,uc⟩ := ap_divide w rc ra nc
  obtain ⟨p,pc⟩ := ap_divide w rc rb nc
  have rr := an_sum_axis w am_unit am_unit two
  obtain ⟨h,hr⟩ := ap_divide w rr (ad_axis w pc) (ri_two_live w two)
  have rh := ad_axis w hr
  have half := (ri_double w two).mp (aq_comm w hr rr)
  obtain ⟨H,hh,_⟩ := am_total w rh h
  obtain ⟨D,uD⟩ := group.reversible.onto u H
  obtain ⟨d,rd,dd⟩ := rr_root w (az_diff_axis w (ad_axis w uc) (am_closed w hh rh) uD)
  obtain ⟨s,hs⟩ := group.reversible.onto h d
  have rs := az_diff_axis w rh rd hs
  obtain ⟨S,ss,_⟩ := am_total w rs s
  obtain ⟨_,sh,_⟩ := am_total w rs h
  obtain ⟨B,sp,_⟩ := am_total w rs p
  have rS := am_closed w ss rs
  obtain ⟨T,rT,sum,_⟩ := ah_sum w rS (am_closed w sp (ad_axis w pc))
  have step := an_swap w hs
  have square := az_expand w step step dd ss sh (aq_comm w sh rh) hh
    (ag_distrib w half sh sh sp) sum
  have cancel := az_difference w (an_swap w square) (zero D).2 (an_swap w uD)
  obtain ⟨i,sc,_⟩ := am_total w rS c
  obtain ⟨j,sb,_⟩ := am_total w rs b
  obtain ⟨_,tc,_⟩ := am_total w rT c
  have ij := ad_right w group sum sc (am_compose w sp pc sb) tc
  have blank := ad_right w group cancel tc uc am_zero_left
  obtain ⟨g,ai⟩ := group.reversible.toProbeSum.total a i
  exact ⟨s,rs,S,i,o,g,b,j,ss,sc,am_zero_right w rS,ai,(zero b).2,sb,
    particle_regroup w ai ij (an_swap w blank)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleProductUnit
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {e o f x : X}

/-- Every nonblank direction contains a unit label. The reciprocal of
    the diagonal is a real square. Either fixed root gives a scaling. -/
theorem particle_product_unit_label (w : rw_marked Q e o f M D₀ P)
    (nx : ¬ SameRow Q x o) : ∃ u a, ap_value Q e o u u e ∧ am_mul Q e o a x u := by
  obtain ⟨d,xx,_⟩ := ap_total w x x
  have square := ro_diag w xx
  have nd : ¬ SameRow Q d o := fun h => nx ((ah_anisotropic w xx).mp h)
  obtain ⟨m,_,_,_,_,md,_⟩ := am_inverse w (am_star_axis w (ro_self w square)) nd
  obtain ⟨a,star,aa⟩ := ro_quot w square (ro_unit w).1 nd md
  obtain ⟨u,ax,_⟩ := am_total w (ad_axis w aa) x
  exact ⟨u,a,aq_norm w xx ax star aa md,ax⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleProductZero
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

/-- Every quadratic vanishes somewhere on the unit shell. A blank
    highest coefficient is the omitted direction of the chart.
    Otherwise the recovered scalar square root supplies a finite slope.
    Homogeneity takes the resulting blank reading to unit norm. -/
theorem particle_product_zero (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : PowerSpace Q e o K r H') :
    ∃ u, ap_value Q e o u u e ∧ H' u o := by
  obtain ⟨a,b,c,ra,rb,rc,fit⟩ := (particle_block_complete w kc two three ph.1).2.2.1 ph.2
  rcases ro_cases w c with co|nc
  · have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
    have north : BlockTwo Q e o f f o o e o :=
      ⟨o,e,o,o,o,e,⟨am_null w,am_unit,f,am_one_left,(zero f).1⟩,
        ⟨am_zero_left,am_zero_left,am_one_left,am_zero_left,am_one_left,am_zero_left,am_one_left⟩,am_refl⟩
    obtain ⟨y,hy,cy⟩ := fit f o o e o north
    have sc : Blend Q e o o o e o a b c o c :=
      ⟨o,o,c,o,c,o,am_zero_left,am_zero_left,am_one_left,am_zero_left,(zero c).1,(zero o).1,(zero c).2⟩
    exact ⟨f,(particle_primitive_basis w).2.2.1,particle_section_rows w kc ph.1 hy
      (am_trans (particle_blend_same w cy sc) co)⟩
  obtain ⟨s,rs,root⟩ := particle_product_root w two ra rb rc nc
  obtain ⟨x,point⟩ := particle_frame_make w am_unit rs
  obtain ⟨z,hx,read⟩ := (particle_block_chart w (d:=o)).2.1 fit s x point
  have blank := particle_section_rows w kc ph.1 hx (particle_ray_same w read root)
  obtain ⟨_,_,_,sy,sum⟩ := point
  have xe := (ap_coordinates w sum sy am_unit).1
  have nx : ¬ SameRow Q x o := fun xo =>
    am_one_live w (ap_unique w (ap_compat w xe xo am_refl am_refl) (ap_zero w e))
  obtain ⟨u,d,uu,dx⟩ := particle_product_unit_label w nx
  obtain ⟨_,_,_,scale,hu⟩ := ph.2 d x u o dx blank
  exact ⟨u,uu,particle_section_rows w kc ph.1 hu ((am_zero w scale).mpr (.inr am_refl))⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleProductEven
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

/-- The turn forced by comparing two reversals selects one order.
    The negative sign on odd orders prevents a proportional partner.
    In order two the recovered zero supplies the second blank. -/
theorem particle_product_double (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (sh : SectionSpan Q e o (fun _ => True) K H')
    (live : ∃ x z, H' x z ∧ ¬ SameRow Q z o)
    (turn : Turn Q e o i)
    (rev : ReverseReading K L R') (cells : ∀ x y, R' x y → K x y e ∧ L x y e)
    (other : ReverseReading K L Z')
    (rotate : ∀ x y, Z' x y ↔ ∃ z, R' x z ∧ am_mul Q e o i z y)
    (left : (∃ S' a, SectionSpan Q e o (fun _ => True) K S' ∧
      PartnerRead Q e o R' H' S' ∧ SectionRatio Q e o H' S' a))
    (right : (∃ S' a, SectionSpan Q e o (fun _ => True) K S' ∧
      PartnerRead Q e o Z' H' S' ∧ SectionRatio Q e o H' S' a)) :
    PowerSpace Q e o K o H' ∨ PowerSpace Q e o K r H' ∧ FrameZeros Q e o H' := by
  obtain ⟨h,gain⟩ := particle_product_turn w kc lp two three sh live rev cells other rotate left right
  obtain ⟨x,z,hx,nz⟩ := live
  obtain ⟨j,order,pow⟩ := (particle_phase_live w kc lp two three i h turn).mp
    ⟨H',x,z,⟨sh,gain⟩,hx,nz⟩
  have pj : PowerSpace Q e o K j H' :=
    ⟨sh,(particle_phase_grade w kc lp two three four turn order sh).mpr ⟨h,pow,gain⟩⟩
  obtain ⟨S',a,ss,partner,ratio⟩ := left
  obtain ⟨g,neg,_⟩ := (an_group w).inverse e
  rcases particle_partner_alternative w kc two three neg order with even|odd
  · rcases (particle_partner_sign w kc two three neg order).1.mp even with jo|jr
    · exact .inl ⟨sh,particle_power_rows w pj.2 jo⟩
    have ph : PowerSpace Q e o K r H' := ⟨sh,particle_power_rows w pj.2 jr⟩
    have root := particle_product_zero w kc two three ph
    have test := (particle_product_reverse w kc lp two three four ph ⟨x,z,hx,nz⟩ rev cells ss partner).1
    exact .inr ⟨ph,test.mpr ⟨root,a,ratio⟩⟩
  exact (particle_partner_odd w kc lp two three rev cells neg odd pj ss partner
    ⟨x,z,hx,nz⟩ ⟨a,ratio⟩).elim


theorem particle_product_even (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (sh : SectionSpan Q e o (fun _ => True) K H')
    (live : ∃ x z, H' x z ∧ ¬ SameRow Q z o)
    (keep : KeepsPartnerLine Q e o K L H') :
    PowerSpace Q e o K o H' ∨ PowerSpace Q e o K r H' ∧ FrameZeros Q e o H' := by
  obtain ⟨R',rev,cells⟩ := particle_reverse_exists w kc lp
  obtain ⟨i,turn⟩ := turn_exists w
  obtain ⟨j,_,ij,_⟩ := am_star_total w (turn_axis w turn)
  have unit : NormAt Q e o i e := ⟨j,ij,(turn_star w turn ij).2⟩
  obtain ⟨Z',other,both,rotate⟩ := particle_reverse_phase w kc lp rev cells unit
  exact particle_product_double w kc lp two three four sh live turn rev cells other rotate
    (keep R' rev cells) (keep Z' other both)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleProductTilt
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {e o f : X}

/-- A quarter-turn and its adjoint sum to zero and multiply to the unit.
    Thus the inverse of one plus the turn has norm squared one half.
    Using this same reading twice gives a unit label off both axes. -/
theorem particle_product_tilt (w : rw_marked Q e o f M D₀ P) :
    ∃ v a b, ap_value Q e o v v e ∧ ap_value Q e o v e a ∧ ap_value Q e o v f b ∧
      ¬ SameRow Q a o ∧ ¬ SameRow Q b o := by
  have add := (an_group w).reversible.toProbeSum.total
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨i,turn⟩ := turn_exists w
  have ai := turn_axis w turn
  obtain ⟨j,aj,ij,_,_⟩ := am_star_total w ai
  obtain ⟨cancel,unit⟩ := turn_star w turn ij
  obtain ⟨c,ei⟩ := add e i
  obtain ⟨d,ej⟩ := add e j
  have ac := an_sum_axis w am_unit ai ei
  have ad := an_sum_axis w am_unit aj ej
  have star := ap_star_add w am_star_one ij ei ej
  obtain ⟨r,cd,_⟩ := am_total w ac d
  have two := az_expand w ei ej cd am_one_left am_one_left (am_one_right w ai) unit
    (an_swap w cancel) (zero e).2
  have nc : ¬ SameRow Q c o := fun co =>
    roc_live w (count_one w) two ((am_zero w cd).mpr (.inl co))
  obtain ⟨a,aa,na,_,ca,_⟩ := am_inverse w ac nc
  obtain ⟨b,_,ab,_,_⟩ := am_star_total w aa
  obtain ⟨p,db,_⟩ := am_total w ad b
  have pe := am_star_congr w (ac_star_product w star ab ca db) am_star_one am_refl
  obtain ⟨h,norm,_⟩ := am_total w aa b
  have rh := aq_quad w ca (am_move w db am_refl am_refl pe) cd norm am_one_left
  have hh := ad_right w (an_group w) two am_one_left am_one_left rh
  obtain ⟨v,_,_,_,af,av⟩ := particle_frame_make w aa aa
  obtain ⟨ve,vf⟩ := ap_coordinates w av af aa
  exact ⟨v,a,a,ap_formula w av af av af ab ab norm norm hh,ve,vf,na,na⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleProductUnique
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

/-- Pointwise multiplication gives exactly one output graph inside
    the entire compact span, even before individual calibration. -/
theorem particle_product_unique (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pf : PowerSpace Q e o K e F') (pg : PowerSpace Q e o K e G') :
    ∃ H', PowerSpace Q e o K r H' ∧ SectionProduct Q e o F' G' H' ∧
      ∀ S', SectionSpan Q e o (fun _ => True) K S' → SectionProduct Q e o F' G' S' →
        ∀ x a, H' x a ↔ S' x a := by
  obtain ⟨H',ph,prod⟩ := particle_product_make w kc two three pf pg
  refine ⟨H',ph,prod,?_⟩
  intro S' ss other x a
  obtain ⟨b,fx⟩ := (particle_span w kc two three pf.1 x).1
  obtain ⟨c,gx⟩ := (particle_span w kc two three pg.1 x).1
  constructor
  · intro ha
    obtain ⟨d,sd⟩ := (particle_span w kc two three ss x).1
    exact particle_section_rows w kc ss sd
      (am_congr w (other x b c d fx gx sd) (prod x b c a fx gx ha) am_refl am_refl)
  intro sa
  obtain ⟨d,hd⟩ := (particle_span w kc two three ph.1 x).1
  exact particle_section_rows w kc ph.1 hd
    (am_congr w (prod x b c d fx gx hd) (other x b c a fx gx sa) am_refl am_refl)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleProductLine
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

/-- Each factor admits some critical completion. The same two factors
    pass the pairing test together exactly when partner reversal
    preserves the product line, for any allowed reversal. -/
theorem particle_product_line (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (left : ∃ A', PairResolution Q e o F' A') (right : ∃ B', PairResolution Q e o G' B')
    (ph : PowerSpace Q e o K r H') (prod : SectionProduct Q e o F' G' H') :
    (∃ x z, H' x z ∧ ¬ SameRow Q z o) ∧
      (AdditiveZeros Q o H' ↔ ∃ a, SectionRatio Q e o F' G' a) ∧
      (FrameZeros Q e o H' ↔ PairResolution Q e o F' G') ∧
      (PairResolution Q e o F' G' → ¬ ∃ a, SectionRatio Q e o F' G' a) ∧
      (ResolvedLine Q e o K L H' ↔ (∃ a, SectionRatio Q e o F' G' a) ∨ PairResolution Q e o F' G') ∧
      (ResolvedLine Q e o K L H' ↔
        ∃ i, ap_value Q e o i i e ∧ LineAt Q e o K L i F' ∧ LineAt Q e o K L i G') ∧
      (∃ i, ap_value Q e o i i e ∧ H' i o) ∧
      (∀ R', ReverseReading K L R' → (∀ x y, R' x y → K x y e ∧ L x y e) →
        ∀ S', SectionSpan Q e o (fun _ => True) K S' → PartnerRead Q e o R' H' S' →
          (PairResolution Q e o F' G' ↔ ∃ a, SectionRatio Q e o H' S' a)) := by
  obtain ⟨_,fa⟩ := left
  obtain ⟨_,gb⟩ := right
  obtain ⟨u,i,ui,first,_⟩ := (particle_resolution_labels w kc lp).mp fa
  obtain ⟨v,_,vj,second,_⟩ := (particle_resolution_labels w kc lp).mp gb
  have pf := (particle_primitive_label w kc two three).mpr ⟨u,first⟩
  have pg := (particle_primitive_label w kc two three).mpr ⟨v,second⟩
  have blank := particle_orbit_product_zero w kc two three pf.1 pg.1 ph.1 prod
  obtain ⟨live,add,frame,apart,alt,common⟩ :=
    particle_product_class w kc lp two three four ui.2.1 vj.2.1 first second ph prod
  have hi := (blank i).mpr (.inl ((first i o).mpr (ap_swap w ui.2.2.2 am_star_zero)))
  have root : ∃ x, ap_value Q e o x x e ∧ H' x o := ⟨i,ui.2.2.1,hi⟩
  refine ⟨live,add,frame,apart,alt,common,root,?_⟩
  intro R' rev cells S' ss partner
  have fix := (particle_product_reverse w kc lp two three four ph live rev cells ss partner).1
  exact frame.symm.trans (fix.trans ⟨fun h => h.2,fun scale => ⟨root,scale⟩⟩)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleProductWitness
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

/-- Hold one individually completable reading fixed. Repeating it,
    completing it, and using another individually completable reading
    at an oblique angle realize all three possibilities. -/
theorem particle_product_witness (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k) :
    ∃ F' G' U' A' B' C',
      PairResolution Q e o F' G' ∧ PairResolution Q e o G' F' ∧
      (∃ V', PairResolution Q e o U' V') ∧
      PowerSpace Q e o K r A' ∧ PowerSpace Q e o K r B' ∧ PowerSpace Q e o K r C' ∧
      SectionProduct Q e o F' F' A' ∧ SectionProduct Q e o F' G' B' ∧ SectionProduct Q e o F' U' C' ∧
      ResolvedLine Q e o K L A' ∧ ¬ FrameZeros Q e o A' ∧
      ResolvedLine Q e o K L B' ∧ FrameZeros Q e o B' ∧
      (∃ x z, C' x z ∧ ¬ SameRow Q z o) ∧
      (¬ ∃ a, SectionRatio Q e o F' U' a) ∧ ¬ PairResolution Q e o F' U' ∧
      ¬ ResolvedLine Q e o K L C' := by
  obtain ⟨_,F',G',pair,first,second,_,_,pf,_,pg,_⟩ := particle_line_basis w kc lp two three
  have base := particle_primitive_basis w
  have swap := (particle_product_pair w kc lp base.2.2.1 base.2.1 second first).mpr
    (ap_swap w base.2.2.2 am_star_zero)
  obtain ⟨v,a,b,vv,ve,vf,na,nb⟩ := particle_product_tilt w
  let U' := fun x z => ap_value Q e o x v z
  have tilted : ∀ x z, U' x z ↔ ap_value Q e o x v z := fun _ _ => Iff.rfl
  have pu := (particle_primitive_label w kc two three).mpr ⟨v,tilted⟩
  obtain ⟨j,frame,_⟩ := frame_complete w vv (am_one_live w)
  have complete : ∃ V', PairResolution Q e o U' V' :=
    ⟨fun x z => ap_value Q e o x j z,(particle_resolution_labels w kc lp).mpr
      ⟨v,j,frame,tilted,fun _ _ => Iff.rfl⟩⟩
  have noPair : ¬ PairResolution Q e o F' U' := by
    intro paired
    have ev := (particle_product_pair w kc lp base.2.1 vv first tilted).mp paired
    exact na (ap_unique w ve (ap_swap w ev am_star_zero))
  have noScale : ¬ ∃ a, SectionRatio Q e o F' U' a := by
    rintro ⟨s,ratio⟩
    have fo := (first f o).mpr (ap_swap w base.2.2.2 am_star_zero)
    obtain ⟨z,fv,_⟩ := ap_total w f v
    have zo := (am_zero w (ratio f o z fo fv)).mpr (.inr am_refl)
    exact nb (ap_unique w vf (ap_swap w (ap_compat w fv am_refl am_refl zo) am_star_zero))
  obtain ⟨A',pa,ff,_⟩ := particle_product_unique w kc two three pf pf
  obtain ⟨B',pb,fg,_⟩ := particle_product_unique w kc two three pf pg
  obtain ⟨C',pc,fu,_⟩ := particle_product_unique w kc two three pf pu
  have left : ∃ V', PairResolution Q e o F' V' := ⟨G',pair⟩
  obtain ⟨_,_,za,apart,ra,_⟩ := particle_product_line w kc lp two three four left left pa ff
  obtain ⟨_,_,zb,_,rb,_⟩ := particle_product_line w kc lp two three four left ⟨F',swap⟩ pb fg
  obtain ⟨live,_,_,_,rc,_⟩ := particle_product_line w kc lp two three four left complete pc fu
  have self : ∃ a, SectionRatio Q e o F' F' a :=
    ⟨e,fun _ _ _ fx fy => am_move w am_one_left am_refl am_refl
      (particle_section_single w kc two three pf.1 fx fy)⟩
  exact ⟨F',G',U',A',B',C',pair,swap,complete,pa,pb,pc,ff,fg,fu,
    ra.mpr (.inl self),fun z => apart (za.mp z) self,rb.mpr (.inr pair),zb.mpr pair,
    live,noScale,noPair,fun hit => (rc.mp hit).elim noScale noPair⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticlePairKeep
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

/-- For a homogeneous input one test for equality of partner lines
    suffices, even though it failed on the entire compact span. -/
theorem particle_pair_keep (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : PowerSpace Q e o K j H') (live : ∃ x z, H' x z ∧ ¬ SameRow Q z o)
    (rev : ReverseReading K L R') (cells : ∀ x y, R' x y → K x y e ∧ L x y e)
    (ss : SectionSpan Q e o (fun _ => True) K S') (hs : PartnerRead Q e o R' H' S') :
    (∃ a, SectionRatio Q e o H' S' a) ↔ KeepsPartnerLine Q e o K L H' := by
  constructor
  · rintro ⟨p,ratio⟩ Z' other both
    obtain ⟨T',st,ht⟩ := particle_partner_span w kc lp other ph.1
    obtain ⟨_,_,_,_,all⟩ := particle_partner_global w kc lp two three other both rev cells
    obtain ⟨a,_,⟨_,star,_⟩,move⟩ := all j ⟨H',ph.1,live,ph.2⟩
    have second := (move H' T' S' ph st ss ht hs).1
    obtain ⟨b,ap,_⟩ := am_total w (am_star_axis w star) p
    refine ⟨T',b,st,ht,?_⟩
    intro x z y hx tx
    obtain ⟨d,sx⟩ := (particle_span w kc two three ss x).1
    exact am_compose w ap (ratio x z d hx sx) (second x d y sx tx)
  intro keep
  obtain ⟨T',p,st,ht,ratio⟩ := keep R' rev cells
  have same := particle_partner_unique w kc lp two three rev cells ph.1 ss st hs ht
  exact ⟨p,fun x z y hx sx => ratio x z y hx ((same x y).mp sx)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleSquareEven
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

/-- For opposite readings g + k and g + l, the even part of their
    pointwise squares is g² + k². Neither input needs to be live. -/
theorem particle_square_even (w : rw_marked Q e o f M D₀ P)
    (nk : IntrinsicSum Q k l o) (gz : IntrinsicSum Q g k z) (gy : IntrinsicSum Q g l y)
    (nm : IntrinsicSum Q m n o) (gz' : IntrinsicSum Q G m Z) (gy' : IntrinsicSum Q G n Y)
    (zz : am_mul Q e o z z Z) (yy : am_mul Q e o y y Y)
    (gg : am_mul Q e o g g a) (kk : am_mul Q e o k k b) : IntrinsicSum Q a b G := by
  have law := an_group w
  have add := law.reversible.toProbeSum.total
  have zero := law.reversible.toProbeSum.zero (ra_origin w)
  have rg := ad_axis w gg
  have rk := ad_axis w kk
  have rl := az_diff_axis w rk (am_null w) nk
  obtain ⟨d,gd⟩ := add g g
  obtain ⟨h,kh⟩ := add k k
  have zy := raq_medial w gd nk gz gy (zero d).2
  have yh := az_rotate w (ro_back w gy (an_swap w nk)) kh gz
  -- Group Z + Y as g(z + y) + k(z - y).
  obtain ⟨_,gZ,_⟩ := am_total w rg z
  obtain ⟨_,gY,_⟩ := am_total w rg y
  obtain ⟨_,kZ,_⟩ := am_total w rk z
  obtain ⟨_,kY,_⟩ := am_total w rk y
  obtain ⟨_,lY,_⟩ := am_total w rl y
  obtain ⟨_,gD,_⟩ := am_total w rg d
  obtain ⟨_,kH,_⟩ := am_total w rk h
  have left := ag_distrib w zy gZ gY gD
  have right := ro_back w (an_swap w (ag_distrib w yh kY kH kZ))
    (ad_right w law nk kY lY am_zero_left)
  obtain ⟨q,dbl⟩ := add G G
  have total := raq_medial w dbl nm gz' gy' (zero q).2
  have grouped := raq_medial w (ad_right w law gz gZ kZ zz)
    (ad_right w law gy gY lY yy) left right total
  obtain ⟨s,ab⟩ := add a b
  have ss := raq_medial w (ag_distrib w gd gg gg gD) (ag_distrib w kh kk kk kH) ab ab grouped
  exact (ag_rows w am_refl am_refl (ri_half_unique w ss dbl am_refl)).mp ab

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleSquareSample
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

/-- The blank reading of F at zero eliminates the constant
    coefficient on every ray, including a blank ray. -/
theorem particle_square_blank (w : rw_marked Q e o f M D₀ P)
    (law : RayLaw Q e o F' x a b c d) (blank : F' o o) : SameRow Q a o := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  exact particle_ray_same w (s := o) (a := a) (b := b) (c := c) (d := d)
    ⟨o,o,o,a,b,o,am_zero_left,am_zero_left,am_zero_left,(zero a).2,(zero b).2,
      am_zero_left,(zero a).2⟩ (law o o o am_zero_left blank)


/-- Compare the even parts of the squared readings and the
    proposed compact section at two opposite displacements. -/
theorem particle_square_sample (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sg : SectionSpan Q e o (fun _ => True) K G')
    (square : SectionProduct Q e o F' F' G')
    (law : RayLaw Q e o F' x o b c d) (out : RayLaw Q e o G' x o B C D)
    (st : IntrinsicSum Q s p o) (ss : am_mul Q e o s s u) :
    ∃ g v h k W, am_mul Q e o u c g ∧ am_mul Q e o u d v ∧
      IntrinsicSum Q b v h ∧ am_mul Q e o s h k ∧ am_mul Q e o u C W ∧
      ∀ a l, am_mul Q e o g g a → am_mul Q e o k k l → IntrinsicSum Q a l W := by
  have rp := az_diff_axis w (ad_axis w ss) (am_null w) st
  obtain ⟨i,sx,_⟩ := am_total w (ad_axis w ss) x
  obtain ⟨j,px,_⟩ := am_total w rp x
  obtain ⟨z,iz⟩ := (particle_span w kc two three sf i).1
  obtain ⟨y,jy⟩ := (particle_span w kc two three sf j).1
  obtain ⟨Z,iZ⟩ := (particle_span w kc two three sg i).1
  obtain ⟨Y,jY⟩ := (particle_span w kc two three sg j).1
  obtain ⟨a,v,g,h,k,l,ua,uv,ag,bv,sk,pl,gk,gl⟩ :=
    particle_ray_factor w st ss (law s i z sx iz) (law p j y px jy)
  obtain ⟨A,_,W,_,_,_,uA,_,AW,_,sm,pn,Wm,Wn⟩ :=
    particle_ray_factor w st ss (out s i Z sx iZ) (out p j Y px jY)
  have ga := (rc_add_zero w am_refl).mp (an_swap w ag)
  have WA := (rc_add_zero w am_refl).mp (an_swap w AW)
  refine ⟨g,v,h,k,W,am_move w ua am_refl am_refl ga,uv,bv,sk,am_move w uA am_refl am_refl WA,?_⟩
  intro a l gg kk
  exact particle_square_even w (ad_right w (an_group w) st sk pl am_zero_left) gk gl
    (ad_right w (an_group w) st sm pn am_zero_left) Wm Wn
    (square _ _ _ _ iz iz iZ) (square _ _ _ _ jy jy jY) gg kk

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleSquareSlope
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

/-- Comparing opposite inputs removes the linear term. At the unit and
    a quarter-turn the remaining squares have opposite signs, forcing
    the slope to vanish. The unit reading then fixes the linear term. -/
theorem particle_square_slope (w : rw_marked Q e o f M D₀ P)
    (rb : Aligned Q e b) (rc : Aligned Q e c) (rd : Aligned Q e d)
    (test : ∀ s, Aligned Q e s → (¬ SameRow Q s o) → ∃ u v h y,
      am_mul Q e o s c u ∧ am_mul Q e o s d v ∧ IntrinsicSum Q b v h ∧
      am_mul Q e o h h y ∧ IntrinsicSum Q u y C) :
    SameRow Q c o ∧ SameRow Q d o := by
  have law := an_group w
  have zero := law.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨B,bb,_⟩ := am_total w rb b
  obtain ⟨D,dd,_⟩ := am_total w rd d
  have even {s a p : X} (ns : ¬ SameRow Q s o)
      (ss : am_mul Q e o s s a) (aD : am_mul Q e o a D p) :
      IntrinsicSum Q B p C := by
    have rs := ad_axis w ss
    obtain ⟨t,st,ts⟩ := law.inverse s
    have rt := az_diff_axis w rs (am_null w) st
    have nt : ¬ SameRow Q t o := fun to' => ns ((rc_add_zero w to').mp st)
    obtain ⟨u,v,h,y,sc,sd,bv,hh,uy⟩ := test s rs ns
    obtain ⟨m,k,l,z,tc,td,bk,ll,mz⟩ := test t rt nt
    have mu := ag_distrib w ts (aq_comm w tc rc) (aq_comm w sc rc) (am_zero_right w rc)
    have vk := ad_right w law st sd td am_zero_left
    have Cm := an_swap w (az_rotate w mu uy (zero y).1)
    have Cu := an_swap w (az_rotate w (an_swap w mu) mz (zero z).1)
    exact particle_square_even w vk bv bk mu Cm Cu hh ll bb (aq_quad w ss dd sd sd aD)
  obtain ⟨i,n,en,ii⟩ := turn_exists w
  have ni : ¬ SameRow Q i o := fun io => (an_axis w en).2 ((am_zero w ii).mpr (.inl io))
  obtain ⟨N,neg,_⟩ := law.inverse D
  have pos := even (am_one_live w) am_one_left am_one_left
  have opp := even ni ii ((an_left w en).mpr neg)
  have Dz := (an_fixed w neg).mp (law.cancel pos opp am_refl)
  have dz := ((am_zero w dd).mp Dz).elim (fun h => h) (fun h => h)
  obtain ⟨u,v,h,y,ec,ed,bv,hh,uy⟩ := test e am_unit (am_one_live w)
  have bh := (rc_add_zero w ((am_zero w ed).mpr (.inr dz))).mp bv
  have yC := am_trans (am_congr w hh bb (am_rev bh) (am_rev bh)) ((rc_add_zero w Dz).mp pos)
  have uz := law.cancel (an_swap w uy) ((rc_add_zero w am_refl).mpr yC) am_refl
  exact ⟨((am_zero w ec).mp uz).resolve_left (am_one_live w),dz⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleSquareRay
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

/-- Write F(s x) as s b + s² c + s³ d on the recovered ray.
    Its square has even part s² C. Comparing opposite readings and
    cancelling u = s² gives C = u c² + (b + u d)² for every nonzero u. -/
theorem particle_square_ray (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sg : SectionSpan Q e o (fun _ => True) K G')
    (square : SectionProduct Q e o F' F' G')
    (law : RayLaw Q e o F' x o b c d) (out : RayLaw Q e o G' x o B C D)
    (rb : Aligned Q e b) (rc : Aligned Q e c) (rd : Aligned Q e d) :
    SameRow Q c o ∧ SameRow Q d o := by
  obtain ⟨q,cc,_⟩ := am_total w rc c
  have test : ∀ u, Aligned Q e u → (¬ SameRow Q u o) → ∃ a v h y,
      am_mul Q e o u q a ∧ am_mul Q e o u d v ∧ IntrinsicSum Q b v h ∧
      am_mul Q e o h h y ∧ IntrinsicSum Q a y C := by
    intro u ru nu
    obtain ⟨s,_,ss⟩ := rr_root w ru
    obtain ⟨p,sp,_⟩ := (an_group w).inverse s
    obtain ⟨g,v,h,k,W,uc,ud,bv,sk,uC,even⟩ :=
      particle_square_sample w kc two three sf sg square law out sp ss
    obtain ⟨a,uq,_⟩ := am_total w ru q
    obtain ⟨y,hh,_⟩ := am_total w (an_sum_axis w rb (am_closed w ud rd) bv) h
    obtain ⟨l,uy,_⟩ := am_total w ru y
    obtain ⟨j,ua,_⟩ := am_total w ru a
    obtain ⟨m,uu,_⟩ := am_total w ru u
    have gg := aq_quad w uu cc uc uc (am_compose w uu uq ua)
    have kk := aq_quad w ss hh sk sk uy
    obtain ⟨z,ay⟩ := (an_group w).reversible.toProbeSum.total a y
    obtain ⟨n,uz,_⟩ := am_total w ru z
    have nW := (an_group w).single (ag_distrib w ay ua uy uz) (even j l gg kk)
    exact ⟨a,v,h,y,uq,ud,bv,hh,(ag_rows w am_refl am_refl ((am_cancel w nu uz uC).mpr nW)).mp ay⟩
  obtain ⟨qo,doo⟩ := particle_square_slope w rb (am_closed w cc rc) rd test
  exact ⟨((am_zero w cc).mp qo).elim (fun h => h) (fun h => h),doo⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleSquareLinear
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

/-- A centered section with a compact square has a linear reading
    on every ray. No single-order hypothesis is used. -/
theorem particle_square_linear (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sg : SectionSpan Q e o (fun _ => True) K G')
    (square : SectionProduct Q e o F' F' G')
    (blank : F' o o) : SectionPower Q e o F' e := by
  obtain ⟨q,go⟩ := (particle_span w kc two three sg o).1
  have go' := particle_section_rows w kc sg go ((am_zero w (square o o o q blank blank go)).mpr (.inl am_refl))
  obtain ⟨i,hi⟩ := turn_exists w
  obtain ⟨_,_,_,_,_,sb,sc,sd,_,_,_,_,take,_⟩ := particle_components w kc two three sf hi
  intro s x y z sx fx
  obtain ⟨a,b,c,d,ray⟩ := (particle_span w kc two three sf x).2
  obtain ⟨A,B,C,D,sq⟩ := (particle_span w kc two three sg x).2
  obtain ⟨_,xb,xc,xd⟩ := take _ _ _ _ _ ray
  have law : RayLaw Q e o F' x o b c d :=
    fun _ _ _ h v => particle_ray_rows w (ray _ _ _ h v)
      ⟨particle_square_blank w ray blank,am_refl,am_refl,am_refl⟩
  have out : RayLaw Q e o G' x o B C D :=
    fun _ _ _ h v => particle_ray_rows w (sq _ _ _ h v)
      ⟨particle_square_blank w sq go',am_refl,am_refl,am_refl⟩
  obtain ⟨co,doo⟩ := particle_square_ray w kc two three sf sg square law out
    (particle_section_aligned w kc sb xb) (particle_section_aligned w kc sc xc)
    (particle_section_aligned w kc sd xd)
  have linear : ∀ u v l, am_mul Q e o u x v → F' v l → am_mul Q e o u b l := by
    intro u v l uv vl
    obtain ⟨_,_,_,_,_,_,_,mc,md,op,bh,un,gl⟩ := law u v l uv vl
    have gz := am_rev ((rc_add_zero w ((am_zero w mc).mpr (.inr co))).mp op)
    have bn := (rc_add_zero w ((am_zero w md).mpr (.inr doo))).mp bh
    exact am_move w un am_refl (am_rev bn) ((rc_add_zero w gz).mp (an_swap w gl))
  obtain ⟨v,fy⟩ := (particle_span w kc two three sf y).1
  have bz : SameRow Q b z := am_congr w am_one_left (linear e x z am_one_left fx) am_refl am_refl
  exact ⟨s,v,rpow_one w (ad_axis w sx),am_move w (linear s y v sx fy) am_refl bz am_refl,fy⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleSquareExact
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

/-- The centered sections which still have their pointwise square
    in the compact span are exactly the first-order sections.
    There is no liveness, order or partner condition in this test. -/
theorem particle_square_exact (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sf : SectionSpan Q e o (fun _ => True) K F') :
    (F' o o ∧ ∃ H', SectionSpan Q e o (fun _ => True) K H' ∧ SectionProduct Q e o F' F' H') ↔
      PowerSpace Q e o K e F' := by
  constructor
  · rintro ⟨blank,_,sg,sq⟩
    exact ⟨sf,particle_square_linear w kc two three sf sg sq blank⟩
  intro ph
  obtain ⟨u,label⟩ := (particle_primitive_label w kc two three).mp ph
  obtain ⟨G',pg,square⟩ := particle_product_make w kc two three ph ph
  exact ⟨(label o o).mpr (ap_zero w u),G',pg.1,square⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleSquareCenter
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

/-- For H = a + F, form H² as aH + (aF + F²). Only the given
    square needs a witness in the compact span. -/
theorem particle_square_shift (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sh : SectionSpan Q e o (fun _ => True) K H') (ra : Aligned Q e a)
    (shift : ∀ x y z, F' x y → H' x z → IntrinsicSum Q a y z)
    (square : ∃ G', SectionSpan Q e o (fun _ => True) K G' ∧ SectionProduct Q e o F' F' G') :
    ∃ G', SectionSpan Q e o (fun _ => True) K G' ∧ SectionProduct Q e o H' H' G' := by
  obtain ⟨G',sg,sq⟩ := square
  refine ⟨SectionAdd Q (SectionScale Q e o a H')
    (SectionAdd Q (SectionScale Q e o a F') G'),?_,?_⟩
  · intro S col mul add eq
    exact add _ _ (mul a H' ra (sh S col mul add eq))
      (add _ _ (mul a F' ra (sf S col mul add eq)) (sg S col mul add eq))
  rintro x u v z hu hv ⟨p,j,⟨h,hh,ah⟩,⟨q,s,⟨y,fy,ay⟩,gs,qs⟩,pj⟩
  have law := an_group w
  have ry := particle_section_aligned w kc sf fy
  obtain ⟨_,yv,_⟩ := am_total w ry v
  have sum := ag_distrib w (shift x y v fy hv) (aq_comm w ay ry) (sq x y y s fy fy gs) yv
  have yj := am_move w yv am_refl am_refl (law.single sum qs)
  have av := am_move w ah am_refl (particle_section_single w kc two three sh hh hv) am_refl
  obtain ⟨_,uv,_⟩ := am_total w (particle_section_aligned w kc sh hu) v
  exact am_move w uv am_refl am_refl
    (law.single (ad_right w law (shift x y u fy hu) av yj uv) pj)


/-- The inverse translation recovers the initial square test, including
    when the offset or the original section vanishes. -/
theorem particle_square_translate (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sh : SectionSpan Q e o (fun _ => True) K H') (ra : Aligned Q e a)
    (shift : ∀ x y z, F' x y → H' x z → IntrinsicSum Q a y z) :
    (∃ G', SectionSpan Q e o (fun _ => True) K G' ∧ SectionProduct Q e o F' F' G') ↔
      ∃ G', SectionSpan Q e o (fun _ => True) K G' ∧ SectionProduct Q e o H' H' G' := by
  obtain ⟨b,ab,ba⟩ := (an_group w).inverse a
  have rb := az_diff_axis w ra (am_null w) ab
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have back : ∀ x z y, H' x z → F' x y → IntrinsicSum Q b z y :=
    fun x z y hz fy => az_rotate w ba (shift x y z fy hz) (zero y).1
  exact ⟨particle_square_shift w kc two three sf sh ra shift,
    particle_square_shift w kc two three sh sf rb back⟩


/-- Subtract the origin reading using the compact column at the origin.
    The centered section has the same square test as the given section. -/
theorem particle_square_center (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sh : SectionSpan Q e o (fun _ => True) K H') :
    ∃ a F', H' o a ∧ SectionSpan Q e o (fun _ => True) K F' ∧ F' o o ∧
      (∀ x y z, F' x y → H' x z → IntrinsicSum Q a y z) ∧
      ((∃ G', SectionSpan Q e o (fun _ => True) K G' ∧ SectionProduct Q e o H' H' G') ↔
        ∃ G', SectionSpan Q e o (fun _ => True) K G' ∧ SectionProduct Q e o F' F' G') := by
  obtain ⟨a,oa⟩ := (particle_span w kc two three sh o).1
  have ra := particle_section_aligned w kc sh oa
  obtain ⟨b,ab,ba⟩ := (an_group w).inverse a
  have rb := az_diff_axis w ra (am_null w) ab
  let F' := SectionAdd Q (SectionScale Q e o b (fun x z => K x o z)) H'
  have sf : SectionSpan Q e o (fun _ => True) K F' := fun S col mul add eq =>
    add _ _ (mul b _ rb (particle_column Q e o K o S col mul add eq)) (sh S col mul add eq)
  have read : ∀ x z y, H' x z → IntrinsicSum Q b z y → F' x y :=
    fun x z _ hz bz => ⟨b,z,⟨e,(kc x o e).mpr (ac_unit w (ap_null w (ra_origin w) x)).1,
      am_one_right w rb⟩,hz,bz⟩
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have shift : ∀ x y z, F' x y → H' x z → IntrinsicSum Q a y z := by
    intro x y z fy hz
    obtain ⟨u,bz⟩ := (an_group w).reversible.toProbeSum.total b z
    have uy := particle_section_single w kc two three sf (read x z u hz bz) fy
    exact (ag_rows w am_refl uy am_refl).mp (az_rotate w ab bz (zero z).1)
  exact ⟨a,F',oa,sf,read o a o oa ba,shift,
    (particle_square_translate w kc two three sf sh ra shift).symm⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleSquareMotion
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

/-- Exact agreement on both outputs is itself a common motion.
    Requiring even one-way containment of a motion in this comparison
    already determines its entire graph. -/
theorem particle_square_motion (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (first : PairResolution Q e o F' G') (second : PairResolution Q e o A' B') :
    ∃ R', TableAction K R' ∧ TableAction L R' ∧
      (∀ x y, R' x y ↔ ∀ z, (F' x z ↔ A' y z) ∧ (G' x z ↔ B' y z)) ∧
      ∀ S', TableAction K S' →
        (∀ x y, S' x y → ∀ z, (F' x z ↔ A' y z) ∧ (G' x z ↔ B' y z)) →
          Equivalent R' S' := by
  obtain ⟨u,v,basis,fu,gv⟩ := (particle_resolution_labels w kc lp).mp first
  obtain ⟨i,j,target,ai,bj⟩ := (particle_resolution_labels w kc lp).mp second
  obtain ⟨R',ck,cl,ui,vj⟩ := frame_action w kc lp basis target
  have agrees : ∀ x y, R' x y → ∀ z, (F' x z ↔ A' y z) ∧ (G' x z ↔ B' y z) := by
    intro x y xy z
    exact ⟨(fu x z).trans ((particle_primitive_move w kc lp ck ui x y xy z).trans (ai y z).symm),
      (gv x z).trans ((particle_primitive_move w kc lp ck vj x y xy z).trans (bj y z).symm)⟩
  have exactGraph : ∀ x y, R' x y ↔ ∀ z, (F' x z ↔ A' y z) ∧ (G' x z ↔ B' y z) := by
    intro x y
    refine ⟨agrees x y,?_⟩
    intro matchAll
    obtain ⟨p,xp⟩ := ck.total x
    obtain ⟨a,fa⟩ := first.1.1 x
    obtain ⟨b,gb⟩ := first.2.1.1 x
    have py := frame_separates w target
      ((ai p a).mp ((agrees x p xp a).1.mp fa)) ((ai y a).mp ((matchAll a).1.mp fa))
      ((bj p b).mp ((agrees x p xp b).2.mp gb)) ((bj y b).mp ((matchAll b).2.mp gb))
    exact ck.respects am_refl ((hs_point_rows w kc lp p y).2.mp py) xp
  refine ⟨R',ck,cl,exactGraph,?_⟩
  intro S' sk all
  have back : ∀ x y, R' x y → S' x y := by
    intro x y xy
    obtain ⟨p,xp⟩ := sk.total x
    have py := (hs_action_linear w kc lp ck).2.1 ((exactGraph x p).mpr (all x p xp)) xy
    exact sk.respects am_refl ((hs_point_rows w kc lp p y).2.mp py) xp
  exact frame_action_unique w kc lp target ck sk ui vj (back u i ui) (back v j vj)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleDiagonalRead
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

/-- Compare the sum of the two squared magnitudes with one
    reading. This only refers to recovered scalar operations. -/
def JointNorm (Q : X → X → Prop) (e o a b n : X) : Prop :=
  ∃ p q, NormAt Q e o a p ∧ NormAt Q e o b q ∧ IntrinsicSum Q p q n


/-- At each point compare the actual diagonal with the sum of
    the two output norms there. No comparison between different
    points, scaling response, or relation between F and G occurs. -/
def DiagonalPair (Q : X → X → Prop) (e o : X) (F' G' : X → X → Prop) : Prop :=
  ∀ x a b, F' x a → G' x b → ∃ n, JointNorm Q e o a b n ∧ ap_value Q e o x x n

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleDiagonalNorm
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

theorem particle_diagonal_total (w : rw_marked Q e o f M D₀ P)
    (ra : Aligned Q e a) (rb : Aligned Q e b) :
    ∃ n, JointNorm Q e o a b n := by
  obtain ⟨p,ap⟩ := scalar_norm w ra
  obtain ⟨q,bq⟩ := scalar_norm w rb
  obtain ⟨n,pq⟩ := (an_group w).reversible.toProbeSum.total p q
  exact ⟨n,p,q,ap,bq,pq⟩


theorem particle_diagonal_pos (w : rw_marked Q e o f M D₀ P)
    (ab : JointNorm Q e o a b n) : ro_real_square Q e o n := by
  obtain ⟨p,q,⟨_,ax,px⟩,⟨_,by',qy⟩,pq⟩ := ab
  exact ro_add w (rr_norm w ax px) (rr_norm w by' qy) pq


theorem particle_diagonal_zero (w : rw_marked Q e o f M D₀ P)
    (ab : JointNorm Q e o a b n) (no : SameRow Q n o) :
    SameRow Q a o ∧ SameRow Q b o := by
  obtain ⟨p,q,pa,qb,pq⟩ := ab
  obtain ⟨po,qo⟩ := ro_proper w (ro_diag w (norm_pair_axis w pa))
    (ro_diag w (norm_pair_axis w qb)) ((ag_rows w am_refl am_refl no).mp pq)
  exact ⟨(norm_zero w pa).mp po,(norm_zero w qb).mp qo⟩


theorem particle_diagonal_rows (w : rw_marked Q e o f M D₀ P)
    (ab : JointNorm Q e o a b n) (nm : SameRow Q n m) : JointNorm Q e o a b m := by
  obtain ⟨p,q,ap,bq,pq⟩ := ab
  exact ⟨p,q,ap,bq,(ag_rows w am_refl am_refl nm).mp pq⟩


/-- Multiplying the two readings by the same scalar multiplies
    their joint diagonal by the norm of that scalar. -/
theorem particle_diagonal_scale (w : rw_marked Q e o f M D₀ P)
    (su : NormAt Q e o s u) (ab : JointNorm Q e o a b n)
    (sa : am_mul Q e o s a x) (sb : am_mul Q e o s b y)
    (un : am_mul Q e o u n m) : JointNorm Q e o x y m := by
  obtain ⟨p,q,pa,qb,pq⟩ := ab
  have ra : Aligned Q e a := by
    obtain ⟨_,az,_⟩ := pa
    exact am_star_axis w az
  have rb : Aligned Q e b := by
    obtain ⟨_,bz,_⟩ := qb
    exact am_star_axis w bz
  obtain ⟨i,xi⟩ := scalar_norm w (am_closed w sa ra)
  obtain ⟨j,yj⟩ := scalar_norm w (am_closed w sb rb)
  exact ⟨i,j,xi,yj,ag_distrib w pq (norm_mul w su pa sa xi) (norm_mul w su qb sb yj) un⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleDiagonalScale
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

/-- All unit phases preserve the scalar norm. -/
theorem particle_diagonal_phase (w : rw_marked Q e o f M D₀ P)
    (pe : NormAt Q e o p e) (su : NormAt Q e o s u)
    (ps : am_mul Q e o p s t) : NormAt Q e o t u := by
  have rs : Aligned Q e s := by
    obtain ⟨_,sm,_⟩ := su
    exact am_star_axis w sm
  obtain ⟨v,tv⟩ := scalar_norm w (am_closed w ps rs)
  have vu := am_congr w (norm_mul w pe su ps tv) am_one_left am_refl am_refl
  obtain ⟨l,tl,vl⟩ := tv
  exact ⟨l,tl,am_move w vl am_refl am_refl vu⟩


theorem particle_diagonal_input (w : rw_marked Q e o f M D₀ P)
    (xx : ap_value Q e o x x n) (su : NormAt Q e o s u)
    (sx : am_mul Q e o s x y) (un : am_mul Q e o u n m) :
    ap_value Q e o y y m := by
  obtain ⟨p,sp,up⟩ := su
  obtain ⟨v,pn,_⟩ := am_total w (am_star_axis w (am_star_rev w sp)) n
  have xy := ah_right w xx sp sx (aq_comm w pn xx.1)
  exact ap_linear w xy sx (particle_reassociate w up pn un)


/-- A diagonal equality at the scaled input yields an exact
    equality of the two polynomial readings there. -/
theorem particle_diagonal_sample (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sg : SectionSpan Q e o (fun _ => True) K G')
    (diag : DiagonalPair Q e o F' G')
    (law : RayLaw Q e o F' x o b c d) (other : RayLaw Q e o G' x o B C D)
    (xx : ap_value Q e o x x n) (su : NormAt Q e o s u)
    (un : am_mul Q e o u n m) :
    ∃ y Y, RayValue Q e o s o b c d y ∧ RayValue Q e o s o B C D Y ∧
      JointNorm Q e o y Y m := by
  have rs : Aligned Q e s := by
    obtain ⟨_,sp,_⟩ := su
    exact am_star_axis w sp
  obtain ⟨z,sx,_⟩ := am_total w rs x
  obtain ⟨y,fy⟩ := (particle_span w kc two three sf z).1
  obtain ⟨Y,gy⟩ := (particle_span w kc two three sg z).1
  obtain ⟨p,hit,zz⟩ := diag z y Y fy gy
  exact ⟨y,Y,law _ _ _ sx fy,other _ _ _ sx gy,particle_diagonal_rows w hit
    (ap_unique w zz (particle_diagonal_input w xx su sx un))⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleDiagonalSplit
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

theorem particle_diagonal_axes (w : rw_marked Q e o f M D₀ P)
    (ab : JointNorm Q e o a b n) : Aligned Q e a ∧ Aligned Q e b := by
  obtain ⟨_,_,⟨_,ac,_⟩,⟨_,bd,_⟩,_⟩ := ab
  exact ⟨am_star_axis w ac,am_star_axis w bd⟩


/-- On opposite inputs a centered cubic gives the same quadratic
    term and opposite copies of the combined odd term. -/
theorem particle_diagonal_split (w : rw_marked Q e o f M D₀ P)
    (sp : IntrinsicSum Q s p o) (ss : am_mul Q e o s s t)
    (left : RayValue Q e o s o b c d y) (right : RayValue Q e o p o b c d z) :
    ∃ g v h k l, am_mul Q e o t c g ∧ am_mul Q e o t d v ∧
      IntrinsicSum Q b v h ∧ am_mul Q e o s h k ∧
      IntrinsicSum Q k l o ∧ IntrinsicSum Q g k y ∧ IntrinsicSum Q g l z := by
  obtain ⟨a,v,g,h,k,l,ta,tv,oa,bv,sk,pl,gk,gl⟩ := particle_ray_factor w sp ss left right
  have ag := (rc_add_zero w am_refl).mp (an_swap w oa)
  exact ⟨g,v,h,k,l,am_move w ta am_refl am_refl ag,tv,bv,sk,
    ad_right w (an_group w) sp sk pl am_zero_left,gk,gl⟩


/-- The two measurements have a common joint norm. We retain
    the opposite readings themselves for comparing the odd terms. -/
theorem particle_diagonal_opposite (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sg : SectionSpan Q e o (fun _ => True) K G')
    (diag : DiagonalPair Q e o F' G')
    (law : RayLaw Q e o F' x o b c d) (other : RayLaw Q e o G' x o B C D)
    (xx : ap_value Q e o x x n)
    (su : NormAt Q e o s u) (ss : am_mul Q e o s s p) (un : am_mul Q e o u n m) :
    ∃ a A v V h H l L₁ y Y z Z k K₁,
      am_mul Q e o p c a ∧ am_mul Q e o p C A ∧
      am_mul Q e o p d v ∧ am_mul Q e o p D V ∧
      IntrinsicSum Q b v h ∧ IntrinsicSum Q B V H ∧
      am_mul Q e o s h k ∧ am_mul Q e o s H K₁ ∧
      IntrinsicSum Q k l o ∧ IntrinsicSum Q K₁ L₁ o ∧
      IntrinsicSum Q a k y ∧ IntrinsicSum Q a l z ∧
      IntrinsicSum Q A K₁ Y ∧ IntrinsicSum Q A L₁ Z ∧
      JointNorm Q e o y Y m ∧ JointNorm Q e o z Z m := by
  obtain ⟨g,eg,ge⟩ := (an_group w).inverse e
  obtain ⟨l,sl,_⟩ := (an_group w).inverse s
  have unit : NormAt Q e o g e := ⟨g,an_self w eg,(an_left w eg).mpr ge⟩
  have lu := particle_diagonal_phase w unit su ((an_left w eg).mpr sl)
  obtain ⟨y,Y,fy,gy,plus⟩ := particle_diagonal_sample w kc two three sf sg diag law other xx su un
  obtain ⟨z,Z,fz,gz,minus⟩ := particle_diagonal_sample w kc two three sf sg diag law other xx lu un
  obtain ⟨a,v,h,k,f₁,ca,dv,bh,sh,kf,ak,af⟩ := particle_diagonal_split w sl ss fy fz
  obtain ⟨A,V,H,Q₁,g₁,CA,DV,BH,sH,kg,AK,Ag⟩ := particle_diagonal_split w sl ss gy gz
  exact ⟨a,A,v,V,h,H,f₁,g₁,y,Y,z,Z,k,Q₁,ca,CA,dv,DV,bh,BH,sh,sH,
    kf,kg,ak,af,AK,Ag,plus,minus⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleDiagonalEven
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
variable {K₁ : X}

/-- In one coordinate the same two mixed pairings give the excess
    at the sum and the deficit at the difference. -/
theorem particle_diagonal_even_axis (w : rw_marked Q e o f M D₀ P)
    (hk : IntrinsicSum Q h k o) (ah : IntrinsicSum Q a h x) (ak : IntrinsicSum Q a k y)
    (na : NormAt Q e o a u) (nh : NormAt Q e o h v)
    (nx : NormAt Q e o x n) (ny : NormAt Q e o y m) (sum : IntrinsicSum Q u v p) :
    ∃ c, IntrinsicSum Q p c n ∧ IntrinsicSum Q c m p := by
  have add := (an_group w).reversible.toProbeSum.total
  have aa := norm_pair_axis w na
  have hh := norm_pair_axis w nh
  obtain ⟨i,ai,_⟩ := ap_total w a h
  obtain ⟨j,hj,_⟩ := ap_total w h a
  obtain ⟨c,ij⟩ := add i j
  have hy := an_swap w (ro_back w ak (an_swap w hk))
  refine ⟨c,?_,plane_gap w aa hh hy (norm_pair_axis w ny) ai hj sum ij⟩
  obtain ⟨r,ui⟩ := add u i
  obtain ⟨s,vj⟩ := add v j
  obtain ⟨_,rs⟩ := add r s
  have xx := ap_add w (ah_add_right w aa ai ah ui)
    (ah_add_right w hj hh ah (an_swap w vj)) ah rs
  exact raq_medial w ui vj sum ij
    ((ag_rows w am_refl am_refl (ap_unique w xx (norm_pair_axis w nx))).mp rs)


/-- Adding the two opposite joint readings cancels the mixed
    pairings in both coordinates, including at zero. -/
theorem particle_diagonal_even (w : rw_marked Q e o f M D₀ P)
    (hk : IntrinsicSum Q h k o) (HK : IntrinsicSum Q H K₁ o)
    (ah : IntrinsicSum Q a h x) (ak : IntrinsicSum Q a k y)
    (bH : IntrinsicSum Q b H X₁) (bK : IntrinsicSum Q b K₁ X₂)
    (ab : JointNorm Q e o a b u) (hH : JointNorm Q e o h H v)
    (plus : JointNorm Q e o x X₁ n) (minus : JointNorm Q e o y X₂ m)
    (sum : IntrinsicSum Q u v p) (dbl : IntrinsicSum Q p p q) :
    IntrinsicSum Q n m q := by
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨A,B,na,nb,AB⟩ := ab
  obtain ⟨C,D,nh,nH,CD⟩ := hH
  obtain ⟨_,_,nx,nX,xx⟩ := plus
  obtain ⟨_,_,ny,nY,yy⟩ := minus
  obtain ⟨s,AC⟩ := add A C
  obtain ⟨t,BD⟩ := add B D
  have st := raq_medial w AB CD AC BD sum
  obtain ⟨i,si,iy⟩ := particle_diagonal_even_axis w hk ah ak na nh nx ny AC
  obtain ⟨j,tj,jY⟩ := particle_diagonal_even_axis w HK bH bK nb nH nX nY BD
  obtain ⟨_,ij⟩ := add i j
  exact defect_assoc w (raq_medial w si tj st ij xx) (raq_medial w iy jY ij yy st) dbl


/-- Equal readings at opposite displacements determine the sum of
    the joint norms of the center and the displacement. -/
theorem particle_diagonal_balance (w : rw_marked Q e o f M D₀ P)
    (hk : IntrinsicSum Q h k o) (HK : IntrinsicSum Q H K₁ o)
    (ah : IntrinsicSum Q a h x) (ak : IntrinsicSum Q a k y)
    (bH : IntrinsicSum Q b H X₁) (bK : IntrinsicSum Q b K₁ X₂)
    (ab : JointNorm Q e o a b u) (hH : JointNorm Q e o h H v)
    (plus : JointNorm Q e o x X₁ n) (minus : JointNorm Q e o y X₂ n) :
    IntrinsicSum Q u v n := by
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨p,sum⟩ := add u v
  obtain ⟨_,dbl⟩ := add p p
  have nn := particle_diagonal_even w hk HK ah ak bH bK ab hH plus minus sum dbl
  exact (ag_rows w am_refl am_refl (ri_half_unique w dbl nn am_refl)).mp sum

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleDiagonalOdd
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

theorem particle_diagonal_square (w : rw_marked Q e o f M D₀ P)
    (su : NormAt Q e o s u) (ss : am_mul Q e o s s p)
    (uu : am_mul Q e o u u q) : NormAt Q e o p q := by
  obtain ⟨a,sa,au⟩ := su
  obtain ⟨b,aa,_⟩ := am_total w (am_star_axis w (am_star_rev w sa)) a
  exact ⟨b,ac_star_product w sa sa ss aa,aq_quad w au au ss aa uu⟩


/-- If u = s s* is nonzero and p = s², the two opposite samples
    determine the contribution of c and the combined odd terms.
    The same displacement acts on both components. -/
theorem particle_diagonal_odd (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sg : SectionSpan Q e o (fun _ => True) K G')
    (diag : DiagonalPair Q e o F' G')
    (law : RayLaw Q e o F' x o b c d) (other : RayLaw Q e o G' x o B C D)
    (xx : ap_value Q e o x x n)
    (jb : JointNorm Q e o b B i) (jc : JointNorm Q e o c C j)
    (jd : JointNorm Q e o d D k) (su : NormAt Q e o s u) (nu : ¬ SameRow Q u o)
    (ss : am_mul Q e o s s p) (uj : am_mul Q e o u j a) :
    ∃ v V h H m, am_mul Q e o p d v ∧ am_mul Q e o p D V ∧
      IntrinsicSum Q b v h ∧ IntrinsicSum Q B V H ∧
      JointNorm Q e o h H m ∧ IntrinsicSum Q a m n := by
  have ru := ad_axis w uj
  obtain ⟨y,un,_⟩ := am_total w ru n
  obtain ⟨_,_,_,_,h,H,_,_,_,_,_,_,_,_,pc,pC,pd,pD,bv,BV,sh,sH,kl,KL,ay,az,AY,AZ,plus,minus⟩ :=
    particle_diagonal_opposite w kc two three sf sg diag law other xx su ss un
  obtain ⟨rb,rB⟩ := particle_diagonal_axes w jb
  obtain ⟨rd,rD⟩ := particle_diagonal_axes w jd
  obtain ⟨m,odd⟩ := particle_diagonal_total w
    (an_sum_axis w rb (am_closed w pd rd) bv) (an_sum_axis w rB (am_closed w pD rD) BV)
  obtain ⟨_,uu,_⟩ := am_total w ru u
  obtain ⟨_,ua,_⟩ := am_total w ru a
  obtain ⟨_,um,_⟩ := am_total w ru m
  have ev := particle_diagonal_scale w (particle_diagonal_square w su ss uu) jc pc pC
    (am_compose w uu uj ua)
  have od := particle_diagonal_scale w su odd sh sH um
  have total := particle_diagonal_balance w kl KL ay az AY AZ ev od plus minus
  obtain ⟨z,am⟩ := (an_group w).reversible.toProbeSum.total a m
  obtain ⟨_,uz,_⟩ := am_total w ru z
  have zn := (am_cancel w nu uz un).mpr ((an_group w).single (ag_distrib w am ua um uz) total)
  exact ⟨_,_,h,H,m,pd,pD,bv,BV,odd,(ag_rows w am_refl am_refl zn).mp am⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleDiagonalTurn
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

/-- The quarter-turn preserves the norm and negates the square.
    A second comparison of opposite values therefore separates
    the two odd coefficients. -/
theorem particle_diagonal_turn (w : rw_marked Q e o f M D₀ P)
    (su : NormAt Q e o s u) (ss : am_mul Q e o s s p) :
    ∃ t q, NormAt Q e o t u ∧ am_mul Q e o t t q ∧ IntrinsicSum Q p q o := by
  obtain ⟨i,hi⟩ := turn_exists w
  have ri := turn_axis w hi
  obtain ⟨b,_,ib,_⟩ := am_star_total w ri
  have ie : NormAt Q e o i e := ⟨b,ib,(turn_star w hi ib).2⟩
  obtain ⟨t,is',_⟩ := am_total w ri s
  obtain ⟨g,eg,ii⟩ := hi
  obtain ⟨q,pq,_⟩ := (an_group w).inverse p
  exact ⟨t,q,particle_diagonal_phase w ie su is',aq_quad w ii ss is' is' ((an_left w eg).mpr pq),pq⟩


/-- The four measurements at s, -s, is, -is give
    u C + (B + u² D) = n for the three joint norms B, C, D.
    No single-order property of either reading is required. -/
theorem particle_diagonal_average (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sg : SectionSpan Q e o (fun _ => True) K G')
    (diag : DiagonalPair Q e o F' G')
    (law : RayLaw Q e o F' x o b c d) (other : RayLaw Q e o G' x o B C D)
    (xx : ap_value Q e o x x n)
    (jb : JointNorm Q e o b B i) (jc : JointNorm Q e o c C j)
    (jd : JointNorm Q e o d D k) (su : NormAt Q e o s u) (nu : ¬ SameRow Q u o)
    (uj : am_mul Q e o u j a) (uu : am_mul Q e o u u q) (qk : am_mul Q e o q k z) :
    ∃ h, IntrinsicSum Q i z h ∧ IntrinsicSum Q a h n := by
  have rs : Aligned Q e s := by
    obtain ⟨_,st,_⟩ := su
    exact am_star_axis w st
  obtain ⟨p,ss,_⟩ := am_total w rs s
  obtain ⟨l,v,lu,ll,pv⟩ := particle_diagonal_turn w su ss
  obtain ⟨_,_,_,_,m,pd,pD,by',BY,ym,am⟩ :=
    particle_diagonal_odd w kc two three sf sg diag law other xx jb jc jd su nu ss uj
  obtain ⟨_,_,_,_,_,vd,vD,bz,BZ,zn,an⟩ :=
    particle_diagonal_odd w kc two three sf sg diag law other xx jb jc jd lu nu ll uj
  have nm := (an_group w).cancel an am am_refl
  have both := particle_diagonal_scale w (particle_diagonal_square w su ss uu) jd pd pD qk
  have dv := ad_right w (an_group w) pv pd vd am_zero_left
  have DV := ad_right w (an_group w) pv pD vD am_zero_left
  exact ⟨m,particle_diagonal_balance w dv DV by' bz BY BZ jb both ym
    (particle_diagonal_rows w zn nm),am⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleDiagonalRadius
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

/-- The sum of two unit squares supplies a self-adjoint scalar of norm two. -/
theorem particle_diagonal_two (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) : ∃ s, NormAt Q e o s r := by
  obtain ⟨s,star,sq⟩ := ro_add w (ro_unit w).1 (ro_unit w).1 two
  exact ⟨s,s,star,sq⟩


/-- Agreement of c + (b + d) and 2c + (b + 4d) at the same row n
    forces both square coefficients to vanish. The common b is arbitrary. -/
theorem particle_diagonal_radius (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (pc : ro_real_square Q e o c) (pd : ro_real_square Q e o d)
    (one : ∃ h, IntrinsicSum Q b d h ∧ IntrinsicSum Q c h n)
    (next : ∃ u v h t, am_mul Q e o r c u ∧ am_mul Q e o r r t ∧ am_mul Q e o t d v ∧
      IntrinsicSum Q b v h ∧ IntrinsicSum Q u h n) :
    SameRow Q c o ∧ SameRow Q d o := by
  obtain ⟨h,bd,ch⟩ := one
  obtain ⟨u,v,k,t,rc,rr,td,bv,uk⟩ := next
  have law := an_group w
  have add := law.reversible.toProbeSum.total
  obtain ⟨x,dd⟩ := add d d
  obtain ⟨y,dx⟩ := add d x
  have rd := (ri_double w two).mpr dd
  have xx := ad_right w law ((ri_double w two).mp rr) rd rd td
  have dy := az_rotate w dd dx xx
  have yh := az_rotate w (an_swap w dy) (an_swap w bd) (an_swap w bv)
  -- The second reading is n + (c + 3d). Cancel n before using properness.
  obtain ⟨z,cy⟩ := add c y
  have nz := raq_medial w ((ri_double w two).mp rc) (an_swap w yh) ch cy uk
  have zo := law.cancel nz (law.reversible.toProbeSum.zero (ra_origin w) n).2 am_refl
  have px := ro_add w pd pd dd
  obtain ⟨co,yo⟩ := ro_proper w pc (ro_add w pd px dx) ((ag_rows w am_refl am_refl zo).mp cy)
  exact ⟨co,(ro_proper w pd px ((ag_rows w am_refl am_refl yo).mp dx)).1⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleDiagonalRay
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

/-- At the two squared radii one and two the same coefficient
    norms occur. Properness removes both higher orders in both
    readings, including on a ray where a component is blank. -/
theorem particle_diagonal_ray (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sg : SectionSpan Q e o (fun _ => True) K G')
    (diag : DiagonalPair Q e o F' G')
    (law : RayLaw Q e o F' x o b c d) (other : RayLaw Q e o G' x o B C D)
    (xx : ap_value Q e o x x n)
    (jb : JointNorm Q e o b B i) (jc : JointNorm Q e o c C j)
    (jd : JointNorm Q e o d D k) :
    SameRow Q c o ∧ SameRow Q C o ∧ SameRow Q d o ∧ SameRow Q D o := by
  have one : NormAt Q e o e e := ⟨e,am_star_one,am_one_left⟩
  have first := particle_diagonal_average w kc two three sf sg diag law other xx jb jc jd
    one (am_one_live w) am_one_left am_one_left am_one_left
  obtain ⟨s,sr⟩ := particle_diagonal_two w two
  have rr := an_sum_axis w am_unit am_unit two
  obtain ⟨u,rj,_⟩ := am_total w rr j
  obtain ⟨v,sq,_⟩ := am_total w rr r
  obtain ⟨z,vk,_⟩ := am_total w (am_closed w sq rr) k
  obtain ⟨h,iz,uh⟩ := particle_diagonal_average w kc two three sf sg diag law other xx jb jc jd
    sr (ri_two_live w two) rj sq vk
  obtain ⟨jo,ko⟩ := particle_diagonal_radius w two (particle_diagonal_pos w jc)
    (particle_diagonal_pos w jd) first ⟨u,z,h,v,rj,sq,vk,iz,uh⟩
  obtain ⟨co,Co⟩ := particle_diagonal_zero w jc jo
  exact ⟨co,Co,particle_diagonal_zero w jd ko⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleDiagonalLinear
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

theorem particle_diagonal_center (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sg : SectionSpan Q e o (fun _ => True) K G')
    (diag : DiagonalPair Q e o F' G') :
    F' o o ∧ G' o o := by
  obtain ⟨a,fa⟩ := (particle_span w kc two three sf o).1
  obtain ⟨b,gb⟩ := (particle_span w kc two three sg o).1
  obtain ⟨_,ab,oo⟩ := diag o a b fa gb
  obtain ⟨ao,bo⟩ := particle_diagonal_zero w ab (ap_unique w oo (ap_zero w o))
  exact ⟨particle_section_rows w kc sf fa ao,particle_section_rows w kc sg gb bo⟩


theorem particle_diagonal_coeff (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sf : SectionSpan Q e o (fun _ => True) K F') (blank : F' o o) (x : X) :
    ∃ b c d, RayLaw Q e o F' x o b c d ∧ Aligned Q e b ∧ Aligned Q e c ∧ Aligned Q e d := by
  obtain ⟨i,hi⟩ := turn_exists w
  obtain ⟨_,_,_,_,_,sb,sc,sd,_,_,_,_,take,_⟩ := particle_components w kc two three sf hi
  obtain ⟨a,b,c,d,ray⟩ := (particle_span w kc two three sf x).2
  obtain ⟨_,xb,xc,xd⟩ := take _ _ _ _ _ ray
  refine ⟨b,c,d,?_,particle_section_aligned w kc sb xb,particle_section_aligned w kc sc xc,
    particle_section_aligned w kc sd xd⟩
  intro s y z sy fy
  exact particle_ray_rows w (ray s y z sy fy)
    ⟨particle_square_blank w ray blank,am_refl,am_refl,am_refl⟩


theorem particle_diagonal_read (w : rw_marked Q e o f M D₀ P)
    (law : RayLaw Q e o F' x o b c d) (co : SameRow Q c o) (doo : SameRow Q d o)
    (sx : am_mul Q e o s x y) (fz : F' y z) : am_mul Q e o s b z := by
  obtain ⟨_,_,_,_,_,_,_,mc,md,op,bh,un,gl⟩ := law s y z sx fz
  have gz := am_rev ((rc_add_zero w ((am_zero w mc).mpr (.inr co))).mp op)
  have bn := (rc_add_zero w ((am_zero w md).mpr (.inr doo))).mp bh
  exact am_move w un am_refl (am_rev bn) ((rc_add_zero w gz).mp (an_swap w gl))


/-- The diagonal forces a first-order response without prescribing
    either a partner or the existence of products of sections. -/
theorem particle_diagonal_linear (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sg : SectionSpan Q e o (fun _ => True) K G')
    (diag : DiagonalPair Q e o F' G') :
    PowerSpace Q e o K e F' := by
  obtain ⟨fo,go⟩ := particle_diagonal_center w kc two three sf sg diag
  refine ⟨sf,?_⟩
  intro s x y z sx fx
  obtain ⟨b,c,d,law,rb,rc,rd⟩ := particle_diagonal_coeff w kc two three sf fo x
  obtain ⟨B,C,D,other,rB,rC,rD⟩ := particle_diagonal_coeff w kc two three sg go x
  obtain ⟨_,jb⟩ := particle_diagonal_total w rb rB
  obtain ⟨_,jc⟩ := particle_diagonal_total w rc rC
  obtain ⟨_,jd⟩ := particle_diagonal_total w rd rD
  obtain ⟨_,xx,_⟩ := ap_total w x x
  obtain ⟨co,_,doo,_⟩ := particle_diagonal_ray w kc two three sf sg diag law other xx jb jc jd
  have bz : SameRow Q b z := am_congr w am_one_left
    (particle_diagonal_read w law co doo am_one_left fx) am_refl am_refl
  obtain ⟨v,fy⟩ := (particle_span w kc two three sf y).1
  exact ⟨s,v,rpow_one w (ad_axis w sx),
    am_move w (particle_diagonal_read w law co doo sx fy) am_refl bz am_refl,fy⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleDiagonalBasis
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

/-- Every label has a unit perpendicular. For a live label normalize
    its companion so that the vanishing comparison survives scaling. -/
theorem particle_diagonal_basis_perp (w : rw_marked Q e o f M D₀ P) (v : X) :
    ∃ x, ap_value Q e o x x e ∧ ap_value Q e o x v o := by
  rcases ro_cases w v with vo|nv
  · exact ⟨e,ap_scalar w am_unit,
      ap_swap w (ap_compat w (ap_zero w e) (am_rev vo) am_refl am_refl) am_star_zero⟩
  obtain ⟨n,vv,_⟩ := ap_total w v v
  have live := fun no => nv ((ah_anisotropic w vv).mp no)
  obtain ⟨y,basis,_⟩ := frame_complete w vv live
  have ny := fun yo => live ((ah_anisotropic w basis.2.2.1).mpr yo)
  obtain ⟨x,a,xx,ay⟩ := particle_product_unit_label w ny
  exact ⟨x,xx,ap_linear w (ap_swap w basis.2.2.2 am_star_zero) ay
    (am_zero_right w (ad_axis w ay))⟩


/-- Read a label's diagonal by sampling its output at both points
    of a unit frame. Reversing both comparisons conjugates the outputs. -/
theorem particle_diagonal_basis_sum (w : rw_marked Q e o f M D₀ P)
    (basis : PlaneFrame Q e o e x y) (xu : ap_value Q e o x u a)
    (yu : ap_value Q e o y u b) (pa : NormAt Q e o a p)
    (qb : NormAt Q e o b q) (sum : IntrinsicSum Q p q n) : ap_value Q e o u u n := by
  obtain ⟨c,ac,cp⟩ := pa
  obtain ⟨d,bd,dq⟩ := qb
  have ca := am_star_rev w ac
  have db := am_star_rev w bd
  have frame := particle_frame_restore w basis (ap_swap w xu ac) (ap_swap w yu bd)
  exact particle_frame_comparison w basis frame frame ca db
    (aq_comm w cp (am_star_axis w ca)) (aq_comm w dq (am_star_axis w db)) sum


/-- At a unit perpendicular to v the first output accounts for
    the entire diagonal. At its companion the first output contributes
    the same square p to the squared length of u and to the balance p + V = 1. -/
theorem particle_diagonal_basis_split (w : rw_marked Q e o f M D₀ P)
    (first : ∀ x a, F' x a ↔ ap_value Q e o x u a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x v a)
    (diag : DiagonalPair Q e o F' G') :
    ∃ p U V, ro_real_square Q e o p ∧ IntrinsicSum Q e p U ∧ IntrinsicSum Q p V e ∧
      ap_value Q e o u u U ∧ ap_value Q e o v v V := by
  obtain ⟨x,xx,xv⟩ := particle_diagonal_basis_perp w v
  obtain ⟨y,basis,_⟩ := frame_complete w xx (am_one_live w)
  obtain ⟨a,xu,_⟩ := ap_total w x u
  obtain ⟨m,⟨h,k,ha,ko,hk⟩,xm⟩ := diag x a o ((first x a).mpr xu) ((second x o).mpr xv)
  have he := am_trans ((rc_add_zero w ((norm_zero w ko).mpr am_refl)).mp hk) (ap_unique w xm xx)
  obtain ⟨b,yu,_⟩ := ap_total w y u
  obtain ⟨c,yv,_⟩ := ap_total w y v
  obtain ⟨n,⟨p,V,pb,Vc,pV⟩,yn⟩ := diag y b c ((first y b).mpr yu) ((second y c).mpr yv)
  obtain ⟨U,hp⟩ := (an_group w).reversible.toProbeSum.total h p
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  exact ⟨p,U,V,ro_diag w (norm_pair_axis w pb),(ag_rows w he am_refl am_refl).mp hp,
    (ag_rows w am_refl am_refl (ap_unique w yn basis.2.2.1)).mp pV,
    particle_diagonal_basis_sum w basis xu yu ha pb hp,
    particle_diagonal_basis_sum w basis xv yv ⟨o,am_star_zero,am_zero_left⟩ Vc (zero V).1⟩


/-- Reversing the labels gives V = 1 + r. Thus the two squares
    r and p sum to zero and both labels have unit diagonal. Testing
    the first label itself now leaves zero for the mixed reading. -/
theorem particle_diagonal_basis (w : rw_marked Q e o f M D₀ P)
    (first : ∀ x a, F' x a ↔ ap_value Q e o x u a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x v a)
    (diag : DiagonalPair Q e o F' G') : PairResolution Q e o F' G' := by
  have swap : DiagonalPair Q e o G' F' := by
    intro x b a gb fa
    obtain ⟨n,⟨p,q,pa,qb,pq⟩,xx⟩ := diag x a b fa gb
    exact ⟨n,⟨q,p,qb,pa,an_swap w pq⟩,xx⟩
  obtain ⟨p,U,V,pp,ep,pV,uu,vv⟩ := particle_diagonal_basis_split w first second diag
  obtain ⟨r,W,_,pr,er,_,vw,_⟩ := particle_diagonal_basis_split w second first swap
  have law := an_group w
  have zero := law.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨s,rp⟩ := law.reversible.toProbeSum.total r p
  have Wp := (ag_rows w (ap_unique w vv vw) am_refl am_refl).mp (an_swap w pV)
  have so := law.cancel (az_rotate w er rp Wp) (zero e).2 am_refl
  obtain ⟨ro,po⟩ := ro_proper w pr pp ((ag_rows w am_refl am_refl so).mp rp)
  have unitU := ap_compat w uu am_refl am_refl (am_rev ((rc_add_zero w po).mp ep))
  have unitV := ap_compat w vw am_refl am_refl (am_rev ((rc_add_zero w ro).mp er))
  obtain ⟨a,uv,_⟩ := ap_total w u v
  obtain ⟨n,⟨h,k,he,ka,hk⟩,un⟩ := diag u e a ((first u e).mpr unitU) ((second u a).mpr uv)
  have eq := norm_unique w he ⟨e,am_star_one,am_one_left⟩
  have ko := law.cancel ((ag_rows w eq am_refl am_refl).mp hk) (zero e).2 (ap_unique w un unitU)
  have perp := ap_compat w uv am_refl am_refl ((norm_zero w ka).mp ko)
  exact particle_frame_resolves w ⟨u,v,⟨am_one_live w,unitU,unitV,perp⟩,first,second⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleDiagonalExact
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

/-- A pair returning all comparisons gives the same diagonal,
    without a span hypothesis. -/
theorem particle_diagonal_self (pair : PairResolution Q e o F' G') :
    DiagonalPair Q e o F' G' := by
  intro x a b fa gb
  obtain ⟨i,j,p,q,z,ai,bj,ap,bq,pq,xx⟩ := pair.2.2 x x a b a b fa gb fa gb
  exact ⟨z,⟨p,q,⟨i,ai,ap⟩,⟨j,bj,bq⟩,pq⟩,xx⟩


theorem particle_diagonal_flip (w : rw_marked Q e o f M D₀ P)
    (diag : DiagonalPair Q e o F' G') : DiagonalPair Q e o G' F' := by
  intro x b a gb fa
  obtain ⟨n,⟨p,q,ap,bq,pq⟩,xx⟩ := diag x a b fa gb
  exact ⟨n,⟨q,p,bq,ap,an_swap w pq⟩,xx⟩


/-- Two arbitrary output tables recover the full pairing exactly
    when they belong to the compact column span and agree on the
    diagonal. In the reverse direction there are no fixed labels,
    homogeneity hypotheses, or chosen reversals. -/
theorem particle_diagonal_exact (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) :
    PairResolution Q e o F' G' ↔
      SectionSpan Q e o (fun _ => True) K F' ∧
      SectionSpan Q e o (fun _ => True) K G' ∧ DiagonalPair Q e o F' G' := by
  constructor
  · intro pair
    obtain ⟨u,v,_,first,second⟩ := (particle_resolution_labels w kc lp).mp pair
    exact ⟨((particle_primitive_label w kc two three).mpr ⟨u,first⟩).1,
      ((particle_primitive_label w kc two three).mpr ⟨v,second⟩).1,particle_diagonal_self pair⟩
  rintro ⟨sf,sg,diag⟩
  obtain ⟨_,first⟩ := (particle_primitive_label w kc two three).mp
    (particle_diagonal_linear w kc two three sf sg diag)
  obtain ⟨_,second⟩ := (particle_primitive_label w kc two three).mp
    (particle_diagonal_linear w kc two three sg sf (particle_diagonal_flip w diag))
  exact particle_diagonal_basis w first second diag

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
