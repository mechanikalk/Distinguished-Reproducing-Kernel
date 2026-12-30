import ThermalCutRise
import ThermalCutInside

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

/-- Insert the same positive test at every emitted z. The lifted
    loss exceeds B+A already at the product, and the actual next
    diagonal lies strictly beyond that product. -/
theorem thermal_cut_jump (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {T : X → X → X → X → Prop}
    (ca : rc_count Q e o a) (cb : rc_count Q e o b)
    (nb : ¬ SameRow Q b o) (bn : IntrinsicSum Q b b n)
    (hot : SameRow Q a n ∨ ro_less Q e o a n)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (eu : IntrinsicSum Q e u o) (sg : am_mul Q e o s G u) (rw : am_mul Q e o r W u)
    (cover : ChannelCoverage Q e o K L a b T)
    (law : ChannelComposition Q e o K L a b T)
    (win : ChannelWindow Q e o K L a b G W T)
    (nx : ¬ SameRow Q x o) (step : WeightedStep Q e o K L a b x y q R S V)
    (pair : T R S I F) (af : IntrinsicSum Q A F I)
    (pa : ro_positive Q e o A) (pf : ro_positive Q e o F)
    (kc : K x x c) (cr : ro_less Q e o c r)
    (kz : K i i z) (kd : K z z d)
    (one : ShellLossAt Q e o K L a b T z B) (last : ShellLossAt Q e o K L a b T d C)
    (ba : IntrinsicSum Q B A h) :
    ro_less Q e o h C := by
  have nz : ¬ SameRow Q z o := by
    intro zo
    obtain ⟨v,ev,nv,_⟩ := thermal_output w k' kz
      (ap_compat w (ap_zero w o) (am_rev zo) (am_rev zo) am_refl)
    exact (ro_rise w nv (ro_unit w) (an_swap w ev)).2 am_refl
  obtain ⟨y',q',R',S',V',I',F',first,hit,bf⟩ := one
  obtain ⟨_,_,sv,p,y₁,q₁,R₁,S₁,V₁,_,_,g,kd',kc',kg,dc,prod,rr,ss,_⟩ :=
    thermal_mixed_step w k' l' first step
  have single := (compact_entries w k').2.1
  have dc' := am_move w dc (single _ _ _ _ kd' kd) (single _ _ _ _ kc' kc) am_refl
  obtain ⟨m,l,xx,zz,ml⟩ := thermal_cut_inside w k' two cr kz kd kg dc'
  have start : MeasuredChannels Q e o K L a b R' S' := ⟨z,y',q',V',first⟩
  have next : MeasuredChannels Q e o K L a b R S := ⟨x,y,q,V,step⟩
  have both : MeasuredChannels Q e o K L a b R₁ S₁ := ⟨p,y₁,q₁,V₁,prod⟩
  obtain ⟨J,f',out⟩ := cover R₁ S₁ both
  obtain ⟨D',fd⟩ := (an_group w).reversible.onto f' J
  have df := an_swap w fd
  have mid : ShellLossAt Q e o K L a b T p D' := ⟨y₁,q₁,R₁,S₁,V₁,J,f',prod,out,df⟩
  have beyond := thermal_cut_rise w k' l' ca cb nb bn hot two three eu sg rw cover law win
    nx step pair af pa pf xx zz ml mid last
  obtain ⟨j,t,ri,sf,ij,ff⟩ :=
    law R' S' R S R₁ S₁ start next both rr ss I' F' I F J f' hit pair out
  obtain ⟨v,pv,sv'⟩ := (thermal_step_order w k' l' nb first).2 nz
  have pV := ro_pos_transfer w pv ((an_group w).cancel sv' sv am_refl)
  obtain ⟨u',m',n',_,_,bu,ra,vf,mn,_⟩ :=
    thermal_cut_increment w sv (am_star_axis w (ro_self w pV.1)) bf af df ri sf ij ff
  have er := thermal_cut_above w k' l' nb bn hot nz first
  have ar := am_star_axis w (ro_self w pa.1)
  have am := thermal_le_scale w pa.1 er (am_one_right w ar) (aq_comm w ra ar)
  have au := thermal_le_lt w am ⟨n',ro_times w pV pf vf,mn⟩
  exact ro_trans w ((thermal_translate w ba bu).mp au) beyond

#print axioms thermal_cut_jump
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
