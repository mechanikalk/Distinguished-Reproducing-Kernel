import ThermalSpreadReturn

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

/-- The first two positive observations have different unweighted
    energy sums. Their measured combinations agree, and this
    comparison already distinguishes every competing coefficient. -/
theorem thermal_spread_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
      (r s c k m p T S D C V G n q T' S' D' C' V' G' u v u' v' E I h l : X),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧
      IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧ am_mul Q e o r r c ∧
      IntrinsicSum Q r s k ∧
      SpreadReport Q e o K L r s k e m p T S D C V G ∧
      SpreadReport Q e o K L r s k r n q T' S' D' C' V' G' ∧
      ro_less Q e o G G' ∧ ro_less Q e o V V' ∧
      IntrinsicSum Q u v e ∧ SpreadMix Q e o u v m p e ∧ SpreadMix Q e o u v D C E ∧
      IntrinsicSum Q u' v' e ∧ SpreadMix Q e o u' v' n q e ∧ SpreadMix Q e o u' v' D' C' I ∧
      am_mul Q e o r E h ∧ IntrinsicSum Q h G c ∧ am_mul Q e o r I l ∧
      IntrinsicSum Q l G' c ∧ ro_less Q e o I E ∧
      ∀ t z, (∃ x y, am_mul Q e o t E x ∧ IntrinsicSum Q x G z ∧
        am_mul Q e o t I y ∧ IntrinsicSum Q y G' z) ↔ SameRow Q t r ∧ SameRow Q z c := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,solution,part,_⟩ := (thermal_spread_return (polar_recover sol ee)).2 e ee
  obtain ⟨r,s,c,k,two,three,four,five,ce,ne,cr,nr,er,make,_,change⟩ := part
  obtain ⟨m,p,T,S,D,C,V,G,one⟩ := make e ce ne
  obtain ⟨n,q,T',S',D',C',V',G',next⟩ := make r cr nr
  obtain ⟨gg,vv,u,v,u',v',E,I,h,l,uv,hit,mix,uv',hit',mix',_,_,re,hg,ri,lg,ie,_,only⟩ :=
    change e m p T S D C V G r n q T' S' D' C' V' G' one next er
  exact ⟨X,Q,e,o,K,L,r,s,c,k,m,p,T,S,D,C,V,G,n,q,T',S',D',C',V',G',u,v,u',v',E,I,h,l,
    ee,origin,solution,two,three,four,five,one,next,gg,vv,uv,hit,mix,uv',hit',mix',re,hg,ri,lg,ie,only⟩

#print axioms thermal_spread_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
