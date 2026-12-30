import ParticleLineAxis

set_option autoImplicit false
set_option genInjectivity false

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

#print axioms particle_line_partner
#print axioms particle_line_partner_gain

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
