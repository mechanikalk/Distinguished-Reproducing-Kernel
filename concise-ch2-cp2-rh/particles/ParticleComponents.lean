import ParticleCutoff
import ParticleSplit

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

/-- A fixed choice of four sections recovers the original
    section at every point. Each obeys its own scaling law for
    all displacements. A component may vanish identically. -/
theorem particle_components (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (sec : SectionSpan Q e o (fun _ => True) K F') (hi : Turn Q e o i) :
    ∃ A' B' C' D' : X → X → Prop,
      SectionSpan Q e o (fun _ => True) K A' ∧ SectionSpan Q e o (fun _ => True) K B' ∧
      SectionSpan Q e o (fun _ => True) K C' ∧ SectionSpan Q e o (fun _ => True) K D' ∧
      SectionPower Q e o A' o ∧ SectionPower Q e o B' e ∧
      SectionPower Q e o C' r ∧ SectionPower Q e o D' t ∧
      (∀ x a b c d, RayLaw Q e o F' x a b c d → A' x a ∧ B' x b ∧ C' x c ∧ D' x d) ∧
      ∀ x z, F' x z → ∃ a b c d g h, A' x a ∧ B' x b ∧ C' x c ∧ D' x d ∧
        IntrinsicSum Q a c g ∧ IntrinsicSum Q b d h ∧ IntrinsicSum Q g h z := by
  obtain ⟨A',B',C',D',aa,bb,cc,dd,take⟩ := particle_split w kc two three sec hi
  have scale : ∀ s x y, am_mul Q e o s x y →
      ∃ a b c d B C D u v, A' x a ∧ B' x b ∧ C' x c ∧ D' x d ∧
        A' y a ∧ B' y B ∧ C' y C ∧ D' y D ∧
        am_mul Q e o s s u ∧ am_mul Q e o s u v ∧
        am_mul Q e o s b B ∧ am_mul Q e o u c C ∧ am_mul Q e o v d D := by
    intro s x y sx
    obtain ⟨a,b,c,d,law⟩ := (particle_span w kc two three sec x).2
    obtain ⟨ax,bx,cx,dx⟩ := take x a b c d law
    have rs := ad_axis w sx
    obtain ⟨u,ss,_⟩ := am_total w rs s
    obtain ⟨v,su,_⟩ := am_total w rs u
    have ru := am_closed w ss rs
    obtain ⟨B,sb,_⟩ := am_total w rs b
    obtain ⟨C,uc,_⟩ := am_total w ru c
    obtain ⟨D,vd,_⟩ := am_total w (am_closed w su ru) d
    obtain ⟨ay,by',cy,dy⟩ := take _ _ _ _ _ (particle_dilate_law w law sx ss su sb uc vd)
    exact ⟨a,b,c,d,B,C,D,u,v,ax,bx,cx,dx,ay,by',cy,dy,ss,su,sb,uc,vd⟩
  refine ⟨A',B',C',D',aa,bb,cc,dd,?_,?_,?_,?_,take,?_⟩
  · intro s x y z sx zz
    obtain ⟨a,_,_,_,_,_,_,_,_,ax,_,_,_,ay,_⟩ := scale s x y sx
    have za := particle_section_single w kc two three aa zz ax
    exact ⟨e,a,rpow_zero (ad_axis w sx),am_move w am_one_left am_refl am_refl za,ay⟩
  · intro s x y z sx zz
    obtain ⟨_,_,_,_,B,_,_,_,_,_,bx,_,_,_,by',_,_,_,_,sb,_⟩ := scale s x y sx
    have bz := particle_section_single w kc two three bb bx zz
    exact ⟨s,B,rpow_one w (ad_axis w sx),am_move w sb am_refl bz am_refl,by'⟩
  · intro s x y z sx zz
    obtain ⟨_,_,_,_,_,C,_,u,_,_,_,cx,_,_,_,cy,_,ss,_,_,uc,_⟩ := scale s x y sx
    have cz := particle_section_single w kc two three cc cx zz
    exact ⟨u,C,rpow_succ (rpow_one w (ad_axis w sx)) two ss,am_move w uc am_refl cz am_refl,cy⟩
  · intro s x y z sx zz
    obtain ⟨_,_,_,_,_,_,D,_,v,_,_,_,dx,_,_,_,dy,ss,su,_,_,vd⟩ := scale s x y sx
    have dz := particle_section_single w kc two three dd dx zz
    have square := rpow_succ (rpow_one w (ad_axis w sx)) two ss
    exact ⟨v,D,rpow_succ square three su,am_move w vd am_refl dz am_refl,dy⟩
  intro x z fz
  obtain ⟨a,b,c,d,law⟩ := (particle_span w kc two three sec x).2
  obtain ⟨ax,bx,cx,dx⟩ := take x a b c d law
  obtain ⟨_,_,_,g,h,_,ee,ec,ed,au,bv,eh,gk⟩ := law e x z am_one_left fz
  have unit := am_congr w ee am_one_left am_refl am_refl
  have uc := am_congr w ec am_one_left unit am_refl
  have vd := am_congr w ed am_one_left unit am_refl
  have kh := am_congr w eh am_one_left am_refl am_refl
  exact ⟨a,b,c,d,g,h,ax,bx,cx,dx,(ag_rows w am_refl uc am_refl).mp au,
    (ag_rows w am_refl vd am_refl).mp bv,(ag_rows w am_refl kh am_refl).mp gk⟩

#print axioms particle_components
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
