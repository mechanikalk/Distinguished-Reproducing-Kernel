import RHOverlapSelection

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w : X}

variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (live : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
variable (common : ∀ x y t, Q y t → ∃ k, Q k k ∧ Contact.Agree Q k x y)
variable (carry : ∀ k x y u v, Q k k → ActiveLink Q x y u v →
      Contact.Agree Q k x y → ¬ ¬ Contact.Agree Q k u v)
include bare live

/-- A populated row on the reference direction sees exactly the
    directions seen by the reference. -/
theorem pencil_move_hit (ee : Q e e) (ex : Contact.A Q e x) (xt : Q x t)
    (ka : Contact.A Q k a) (ea : Q e a) :
    ∃ b, Contact.A Q k b ∧ Q x b := by
  obtain ⟨_,_,p,m⟩ := overlap_reach live (bare_symmetric bare) ee ex xt
  obtain ⟨b,ab⟩ := p.2.1.1 a
  exact ⟨b,(p.2.1.2.2 ab k).mp ka,(p.2.2 m ab).mp ea⟩

/-- Interchange the two directions of a positive comparison. -/
theorem pencil_reciprocal (kk : Q k k) (ka : Contact.A Q k a) (ea : Q e a) :
    ∃ b, Contact.A Q e b ∧ Q k b := by
  have sym := bare_symmetric bare
  obtain ⟨_,_,p,m⟩ := overlap_reach live sym kk ka (sym e a ea)
  obtain ⟨b,be⟩ := p.2.1.2.1 e
  exact ⟨b,(p.2.1.2.2 be e).mpr (.inl am_refl),(p.2.2 m be).mpr (sym e a ea)⟩

/-- A positive entry at a column on the direction fixes the entire
    reading on that direction. -/
theorem pencil_agree_hit (kk : Q k k) (ka : Contact.A Q k a) (xa : Q x a)
    (ya : Q y a) : Contact.Agree Q k x y := by
  have sym := bare_symmetric bare
  obtain ⟨_,_,p,m⟩ := overlap_reach live sym kk ka (sym x a xa)
  exact fun b kb => bare_meeting_reading bare xa ya b
    (local_incidence ((p.1.2.2 m b).mp (local_incidence kb)))

include common in
/-- Interpolate two prescribed columns. One is live on the fixed
    axis and the other has a contact on its perpendicular. -/
theorem pencil_common_contact (ee : Q e e) (ff : Q f f)
    (back : ∀ a, Contact.A Q f a → ¬ Q e a)
    (test : ∀ k, Q k k → (∀ a, Contact.A Q k a → ¬ Q e a) ∨
      ∃ a, Contact.A Q k a ∧ Q e a)
    (ey : Contact.A Q e y) (yu : Q y u) (ft : Contact.A Q f t) (zt : Q z t) :
    ∃ a, Q y a ∧ Q z a := by
  obtain ⟨g,gg,agree⟩ := common z y u yu
  rcases test g gg with quiet|⟨a,ga,ea⟩
  · have silent : ∀ b, Contact.A Q g b → ¬ Q z b := by
      intro b gb zb
      obtain ⟨_,_,p,m⟩ := overlap_reach live (bare_symmetric bare) ee ey yu
      obtain ⟨c,cb⟩ := p.2.1.2.1 b
      exact quiet c ((p.2.1.2.2 cb g).mpr gb)
        ((p.2.2 m cb).mpr ((agree b gb).mp zb))
    have along := (overlap_silence bare live gg ee quiet z).mpr silent
    exact ((overlap_silence bare live ff ee back z).mp along t ft zt).elim
  obtain ⟨b,gb,yb⟩ := pencil_move_hit bare live ee ey yu ga ea
  exact ⟨b,yb,(agree b gb).mpr yb⟩

variable (total : ∀ x, Origin Q x ∨ ∃ t, Q x t)
include total

omit bare in
/-- The classification of a row suffices for the live-axis premise
    in the polarity and coverage arguments. -/
theorem pencil_axis_status (ee : Q e e) (ex : Contact.A Q e x) :
    Origin Q x ∨ ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a := by
  rcases total x with blank|⟨t,xt⟩
  · exact .inl blank
  exact .inr (live e x t ee ex xt)

/-- Testing the reference against all units also settles the
    reading of every point against this one reference. -/
theorem pencil_fixed_read (ff : Q f f)
    (test : ∀ k, Q k k → (∀ a, Contact.A Q k a → ¬ Q f a) ∨
      ∃ a, Contact.A Q k a ∧ Q f a)
    (x : X) :
    (∀ a, Contact.A Q f a → ¬ Q x a) ∨ ∃ a, Contact.A Q f a ∧ Q x a := by
  rcases total x with zero|⟨t,xt⟩
  · exact .inl (fun a _ => zero a)
  obtain ⟨k,kk,dir⟩ := overlap_cover bare
    (fun _ _ => pencil_axis_status live total) xt
  rcases test k kk with silent|⟨b,kb,fb⟩
  · left
    intro a fa xa
    obtain ⟨b,xb,fb⟩ := pencil_reciprocal bare live ff fa xa
    exact silent b ((dir b).mpr xb) fb
  obtain ⟨a,fa,ka⟩ := pencil_reciprocal bare live kk kb fb
  exact .inr (pencil_move_hit bare live kk ((dir x).mpr (.inl am_refl)) xt fa ka)

/-- If the first reference sees k, the perpendicular to k sees the
    second reference. Match any prescribed transverse column there. -/
theorem pencil_perpendicular_row (ee : Q e e) (ff : Q f f)
    (back : ∀ a, Contact.A Q f a → ¬ Q e a)
    (test : ∀ k, Q k k → (∀ a, Contact.A Q k a → ¬ Q f a) ∨
      ∃ a, Contact.A Q k a ∧ Q f a)
    (kk : Q k k) (ka : Contact.A Q k a) (ea : Q e a)
    (fv : Contact.A Q f v) (vx : Q v x) :
    ∃ p, Q p v ∧ ∀ t, Contact.A Q k t → ¬ Q p t := by
  have axis : ∀ e x, Q e e → Contact.A Q e x → Origin Q x ∨
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a :=
    fun _ _ => pencil_axis_status live total
  obtain ⟨j,jj,away,_⟩ := overlap_perpendicular bare live kk
  rcases test j jj with silent|⟨b,jb,fb⟩
  · have ej : Contact.A Q e j := by
      apply (overlap_polar bare axis ff ee back j).mpr
      intro c fc jc
      obtain ⟨b,jb,fb⟩ := pencil_reciprocal bare live ff fc jc
      exact silent b jb fb
    obtain ⟨b,kb,jb⟩ := pencil_move_hit bare live ee ej jj ka ea
    exact (away b kb jb).elim
  obtain ⟨p,jp,vp⟩ := pencil_move_hit bare live ff fv vx jb fb
  exact ⟨p,bare_symmetric bare v p vp,(overlap_polar bare axis kk jj away p).mp jp⟩

include common carry

/-- Two unit rows suffice. Subtract a perpendicular row having the
    required transverse contact. Interpolate the transverse contact
    and the reading of the difference, then cancel the subtraction. -/
theorem pencil_interpolate (ee : Q e e) (ff : Q f f)
    (off : ∀ a, Contact.A Q e a → ¬ Q f a)
    (back : ∀ a, Contact.A Q f a → ¬ Q e a)
    (left : ∀ k, Q k k → (∀ a, Contact.A Q k a → ¬ Q e a) ∨
      ∃ a, Contact.A Q k a ∧ Q e a)
    (right : ∀ k, Q k k → (∀ a, Contact.A Q k a → ¬ Q f a) ∨
      ∃ a, Contact.A Q k a ∧ Q f a)
    (kk : Q k k) (x : X) :
    (∀ t, Contact.A Q k t → ¬ Q x t) ∨ ∃ t, Contact.A Q k t ∧ Q x t := by
  have sym := bare_symmetric bare
  have axis : ∀ e x, Q e e → Contact.A Q e x → Origin Q x ∨
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a :=
    fun _ _ => pencil_axis_status live total
  have side := pencil_fixed_read bare live total ff right x
  rcases left k kk with silent|⟨a,ka,ea⟩
  · have fk : Contact.A Q f k := by
      apply (overlap_polar bare axis ee ff off k).mpr
      intro c ec kc
      obtain ⟨b,kb,eb⟩ := pencil_reciprocal bare live ee ec kc
      exact silent b kb eb
    obtain ⟨_,_,p,m⟩ := overlap_reach live sym ff fk kk
    rcases side with quiet|⟨b,fb,xb⟩
    · exact .inl (fun b kb => quiet b
        (local_incidence ((p.1.2.2 m b).mpr (local_incidence kb))))
    exact .inr ⟨b,local_incidence ((p.1.2.2 m b).mp (local_incidence fb)),xb⟩
  rcases side with quiet|⟨v,fv,xv⟩
  · rcases total x with zero|⟨t,xt⟩
    · exact .inl (fun t _ => zero t)
    have ex := (overlap_polar bare axis ff ee back x).mpr quiet
    exact .inr (pencil_move_hit bare live ee ex xt ka ea)
  obtain ⟨p,pv,quiet⟩ := pencil_perpendicular_row bare live total ee ff back right
    kk ka ea fv (sym x v xv)
  obtain ⟨o,d,_,zero,link,_⟩ := (bare x p v).mp pv
  have same := pencil_agree_hit bare live ff fv xv pv
  have ed : Contact.A Q e d := by
    apply (overlap_polar bare axis ff ee back d).mpr
    intro b fb db
    exact carry f x p d o ff link same (fun h => zero b ((h b fb).mp db))
  rcases total d with blank|⟨t,dt⟩
  · have row := (projection_zero bare zero link).mp blank
    exact .inl (fun b kb xb => quiet b kb ((row b).mp xb))
  obtain ⟨z,kz,dz⟩ := pencil_move_hit bare live ee ed dt ka ea
  obtain ⟨b,eb,kb⟩ := pencil_reciprocal bare live kk ka ea
  obtain ⟨c,ec,zc⟩ := pencil_move_hit bare live kk kz (sym d z dz) eb kb
  obtain ⟨r,vr,zr⟩ := pencil_common_contact bare live common ff ee off right
    fv (sym x v xv) ec zc
  have other : ActiveLink Q r p d o := by
    intro B good
    exact good e ee f f ff off k r p d o (fun silent => silent b eb kb)
      (pencil_agree_hit bare live ff fv (sym v r vr) pv) ed
      (.inr (fun ⟨b,_,ob⟩ => zero b ob))
      (pencil_agree_hit bare live kk kz (sym z r zr) dz)
      (fun b kb => ⟨fun pb => (quiet b kb pb).elim,fun ob => (zero b ob).elim⟩)
  have row := projection_unique bare (active_rev link) (active_rev other)
  exact .inr ⟨z,kz,(row z).mpr (sym z r zr)⟩

#print axioms pencil_move_hit
#print axioms pencil_reciprocal
#print axioms pencil_agree_hit
#print axioms pencil_common_contact
#print axioms pencil_axis_status
#print axioms pencil_fixed_read
#print axioms pencil_perpendicular_row
#print axioms pencil_interpolate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
