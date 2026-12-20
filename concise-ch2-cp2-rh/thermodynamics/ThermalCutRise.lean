import ThermalCutPositive
import ThermalCutIncrement
import ThermalMassPoint
import ThermalWeightQuotient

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

/-- At and above the critical temperature any two observations
    in strict radial order have their reported differences in strict
    order. The quotient step need not be an emitted point. -/
theorem thermal_cut_rise (w : rw_marked Q e o f M D P)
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
    (xx : ap_value Q e o z z m) (zz : ap_value Q e o k k l) (ml : ro_less Q e o m l)
    (one : ShellLossAt Q e o K L a b T z B) (last : ShellLossAt Q e o K L a b T k C) :
    ro_less Q e o B C := by
  obtain ⟨y₁,q₁,R₁,S₁,V₁,I₁,F₁,first,pair₁,bf⟩ := one
  obtain ⟨y₂,q₂,R₂,S₂,V₂,I₂,F₂,final,pair₂,cf⟩ := last
  obtain ⟨pr,ps,nv,sv,z',y',q',R',S',V',nz,other,rr,ss⟩ :=
    thermal_weight_quotient w k' l' ca cb xx zz ml first final
  have one' : MeasuredChannels Q e o K L a b R₁ S₁ := ⟨z,y₁,q₁,V₁,first⟩
  have two' : MeasuredChannels Q e o K L a b R' S' := ⟨z',y',q',V',other⟩
  have both : MeasuredChannels Q e o K L a b R₂ S₂ := ⟨k,y₂,q₂,V₂,final⟩
  obtain ⟨i,g,hit⟩ := cover R' S' two'
  obtain ⟨L',gl⟩ := (an_group w).reversible.onto g i
  have lg := an_swap w gl
  have pl := thermal_cut_positive w k' l' two three eu sg rw nb win nz other hit lg
  have sign := thermal_cut_other w k' l' nb bn hot cover law nx step pair af pa pf nz other hit
  obtain ⟨j,t,rj,st,ij,ft⟩ := law R₁ S₁ R' S' R₂ S₂ one' two' both rr ss I₁ F₁ i g I₂ F₂
    pair₁ hit pair₂
  obtain ⟨d',_,_,_,_,bd,rl,vg,mn,sl,vi,pq⟩ :=
    thermal_cut_increment w sv (am_star_axis w (ro_self w nv)) bf lg cf rj st ij ft
  refine ⟨d',?_,bd⟩
  rcases sign with pi|pg
  · exact ro_rise w (ro_product w nv pi.1 vi) (ro_times w ps pl sl) (an_swap w pq)
  exact ro_rise w (ro_product w nv pg.1 vg) (ro_times w pr pl rl) (an_swap w mn)

#print axioms thermal_cut_rise
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
