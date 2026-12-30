import ThermalCoupledModes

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

/-- Pair the actual form readings at complementary ratios. The
    first product F satisfies mF=(1+m)^2. The second product G
    satisfies (3F+4)G=9F. The inverse readings remain explicit. -/
theorem thermal_coupled_products (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (four : am_mul Q e o r r c) (nine : am_mul Q e o s s d)
    (mp : am_mul Q e o m p e)
    (tt : IntrinsicSum Q T T t) (ss : IntrinsicSum Q S S u) (tu : IntrinsicSum Q t u e)
    (pair : CoupledModes Q e o K L r s m p T S F G a b A N U V) :
    IntrinsicSum Q m p a ∧ IntrinsicSum Q a b A ∧
    IntrinsicSum Q r a F ∧ am_mul Q e o F G N ∧
    ro_positive Q e o F ∧ ro_positive Q e o G ∧ ro_positive Q e o N ∧
    (∃ v, hs_pair Q e o true e v e v N) ∧
    (∃ x y, IntrinsicSum Q e m x ∧ am_mul Q e o x x y ∧ am_mul Q e o m F y) ∧
    (∃ j l, IntrinsicSum Q r b j ∧ am_mul Q e o s j l ∧ am_mul Q e o c G l) ∧
    (∃ z l h, am_mul Q e o s F z ∧ IntrinsicSum Q z c l ∧
      am_mul Q e o l G h ∧ am_mul Q e o d F h) ∧
    ∃ i j h v, am_mul Q e o F i e ∧ am_mul Q e o G j e ∧
      am_mul Q e o c i h ∧ IntrinsicSum Q s h v ∧ am_mul Q e o d j v := by
  obtain ⟨x,W,i,j,B,H,R,y,z,k,l,C,I,J,_,_,_,_,_,_,
    outer,im,inner,kp,xy,wz,ik,jl,bc,rj,_⟩ := pair
  obtain ⟨ei,ej,ij,_,xw,px,pw,pr,formR,α,q,g,t₁,v,rt,ra,sq,at',xt,_,qv,wv,_⟩ :=
    thermal_geometry_read w outer
  obtain ⟨ek,el,kl,_,yz,py,pz,pj,formJ,β,q',g',u₁,v',rs,rb,sp,bu,yu,_,pv,zv,_⟩ :=
    thermal_geometry_read w inner
  have eq := am_congr w rt (thermal_twice w two tt) am_refl am_refl
  have eq' := am_congr w rs (thermal_twice w two ss) am_refl am_refl
  have ab := (ag_rows w eq eq' am_refl).mpr tu
  have xb := am_move w xt am_refl ((an_group w).cancel at' ab am_refl) am_refl
  have ya := am_move w yu am_refl ((an_group w).cancel bu (an_swap w ab) am_refl) am_refl
  obtain ⟨sum,⟨L',h,add,sh,ch⟩,_,a',b',j',t',fu,gv,cf,sj,dg⟩ :=
    thermal_pair_channels w two three four nine ab ra rb sq sp xb ya qv pv wv zv xy wz
  have em := (ag_rows w am_refl im am_refl).mp ei
  have ep := (ag_rows w am_refl kp am_refl).mp ek
  obtain ⟨v₁,mf,xx⟩ := thermal_pair_first w mp em ep xy
  have second := thermal_pair_transfer w (ad_axis w sq) fu gv cf sj dg
  obtain ⟨v₂,form⟩ := formR
  obtain ⟨v₃,form'⟩ := formJ
  exact ⟨(ag_rows w im kp am_refl).mp ik,raq_medial w ij kl ik jl bc,
    raq_medial w ei ek two ik sum,aq_quad w xw yz xy wz rj,
    ro_times w px py xy,ro_times w pw pz wz,ro_times w pr pj rj,thermal_realize w form form' rj,
    ⟨x,v₁,em,xx,mf⟩,⟨L',h,raq_medial w ej el two jl add,sh,ch⟩,second,
    a',b',j',t',fu,gv,cf,sj,dg⟩

#print axioms thermal_coupled_products
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
