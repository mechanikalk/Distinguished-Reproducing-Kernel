import ThermalCutNear
import ThermalCutIncrement
import ThermalCutResidual
import ThermalSquareStep
import ThermalChannelReports

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Every covering report passing the two existing tests has
    a common small step with positive A and F. Its starting
    diagonal lies below the diagonal of every emitted input. -/
theorem thermal_cut_reference (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {T : X → X → X → X → Prop}
    (ca : rc_count Q e o a) (cb : rc_count Q e o b)
    (na : ¬ SameRow Q a o) (nb : ¬ SameRow Q b o) (bn : IntrinsicSum Q b b n)
    (hot : SameRow Q a n ∨ ro_less Q e o a n)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (eu : IntrinsicSum Q e u o) (sg : am_mul Q e o s G u) (rw : am_mul Q e o r W u)
    (cover : ChannelCoverage Q e o K L a b T)
    (law : ChannelComposition Q e o K L a b T)
    (win : ChannelWindow Q e o K L a b G W T) :
    ∃ x y q R S V d A F I, ¬ SameRow Q x o ∧ K x x d ∧ ro_less Q e o d r ∧
      WeightedStep Q e o K L a b x y q R S V ∧ T R S I F ∧ IntrinsicSum Q A F I ∧
      ro_positive Q e o A ∧ ro_positive Q e o F := by
  obtain ⟨x,y,q,R,S,V,H,t,E,C,J,p,v,z,d,h,nx,step,row,px,pa,pv,vv,ve,vc,eh,kd,dr,zz,rh⟩ :=
    thermal_cut_near w k' l' ca cb na nb bn two
  obtain ⟨ps,sr,_⟩ := thermal_cut_factors w k' l' nb bn nx step
  have pr := (ro_pos_iff w).mpr (ro_trans w ((ro_pos_iff w).mp ps) sr)
  have er := thermal_cut_above w k' l' nb bn hot nx step
  obtain ⟨sv,x',y',q',R',S',V',h',t',E',C',J',nx',square,row',rr,ss,hh,ze⟩ :=
    thermal_square_step w k' l' nb step row px pa pv vv ve vc ps sr
  obtain ⟨_,U,N,_,one,_⟩ := thermal_raw_shell w k' l' two three eu sg rw row
  obtain ⟨_,D',N',_,both,_⟩ := thermal_raw_shell w k' l' two three eu sg rw row'
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨i,uu⟩ := add U U
  obtain ⟨j,ii⟩ := add i i
  obtain ⟨pu,jd⟩ := thermal_double_raw w k' l' two three eu sg rw row row' eh hh one both uu ii
  have first : MeasuredChannels Q e o K L a b R S := ⟨x,y,q,V,step⟩
  have last : MeasuredChannels Q e o K L a b R' S' := ⟨x',y',q',V',square⟩
  obtain ⟨I,F,hit⟩ := cover R S first
  obtain ⟨I',F',hit'⟩ := cover R' S' last
  obtain ⟨A,fa⟩ := (an_group w).reversible.onto F I
  obtain ⟨B,fb⟩ := (an_group w).reversible.onto F' I'
  have af := an_swap w fa
  have bf := an_swap w fb
  obtain ⟨l,vl,_⟩ := am_total w (ad_axis w vv) U
  obtain ⟨m,zm,_⟩ := am_total w (ad_axis w ze) D'
  obtain ⟨la,au⟩ := win x y q R S V H t E C J v U N A F I l nx step row ve one hit af vl
  have mb := (win x' y' q' R' S' V' h' t' E' C' J' z D' N' B F' I' m
    nx' square row' ze both hit' bf zm).1
  have pA := (ro_pos_iff w).mpr (thermal_strict_weak w ((ro_pos_iff w).mp (ro_times w pv pu vl)) la)
  obtain ⟨g,pg,sg'⟩ := sr
  have pV := ro_pos_transfer w pg ((an_group w).cancel sg' sv am_refl)
  obtain ⟨b',c',ri,sf,ir,fs⟩ := law R S R S R' S' first first last rr ss I F I F I' F' hit hit hit'
  obtain ⟨l',m',n',_,_,al,ra,vf,mn,_⟩ :=
    thermal_cut_increment w sv (am_star_axis w (ro_self w pV.1)) af af bf ri sf ir fs
  have pn := thermal_cut_residual w er pr (ro_times w pv pv vv) zz rh pu uu ii jd zm mb au ra mn al
  exact ⟨x,y,q,R,S,V,d,A,F,I,nx,kd,dr,step,hit,af,pA,(thermal_sign_factor w pV vf).2 pn⟩

#print axioms thermal_cut_reference
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
