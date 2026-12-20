import ThermalMassReturn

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

/-- A finite positive reading below the common total and the
    strict decrease of that total already occur on the first two
    collections. Neither later product is a recovered count. -/
theorem thermal_mass_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
      (E' H' : X → Prop) (x m z p y m' z' p' n X₁ B₁ X₂ B₂ n' Y₁ C₁ Y₂ C₂ : X)
      (R Z Z' A N A' N' l j l' j' t q h u v : X),
    Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧
    RetentionAfter Q e o K L (SameRow Q o) e E' ∧ RetentionAfter Q e o K L E' e H' ∧
    RadiusPeak Q e o E' x m ∧ NearestContact Q e o E' z p ∧ Q x z ∧
    RadiusPeak Q e o H' y m' ∧ NearestContact Q e o H' z' p' ∧ Q y z' ∧
    am_mul Q e o m p e ∧ am_mul Q e o m' p' e ∧ ro_less Q e o m m' ∧
    EmittedProduct Q e o K L n m e (TotalReport Q e o X₁ B₁) (TotalReport Q e o X₂ B₂) R ∧
    ro_positive Q e o R ∧ ro_less Q e o R Z ∧
    (∀ u, (∀ b, EmittedProduct Q e o K L n m e
      (TotalReport Q e o X₁ B₁) (TotalReport Q e o X₂ B₂) b → RadialLe Q e o b u) ↔ RadialLe Q e o Z u) ∧
    (∀ u, (∀ b, EmittedProduct Q e o K L n' m' e
      (TotalReport Q e o Y₁ C₁) (TotalReport Q e o Y₂ C₂) b → RadialLe Q e o b u) ↔ RadialLe Q e o Z' u) ∧
    ro_positive Q e o Z' ∧ ro_less Q e o Z' Z ∧ ro_less Q e o Z e ∧
    ro_less Q e o N N' ∧ ¬ rc_count Q e o N' ∧ ¬ rc_count Q e o Z' ∧
    EntropyBand Q e o A N l j ∧ EntropyBand Q e o A' N' l' j' ∧ ro_less Q e o j l' ∧
    am_mul Q e o t Z' Z ∧ RadialCell Q e o t q h ∧ IntrinsicSum Q A v A' ∧
    ro_positive Q e o h ∧ ro_less Q e o h u ∧ ro_less Q e o u v := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,solution,part,_⟩ := (thermal_mass_return (polar_recover sol ee)).2 e ee
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,ce,ne,_,_,counts⟩ := part
  obtain ⟨E',x,m,z,p,run,top,near,xz,_,_,mp,_,_,_,_,_,_,A,N,_,_,l,j,n,X₁,B₁,X₂,B₂,Z,
    _,_,_,band,_,_,_,ze,_,⟨R,sample,pr,rz⟩,sup,_,later⟩ := counts e ce ne
  obtain ⟨_,H',y,m',z',p',_,next,_,_,high,least,yz,_,nv,mn,_,
    _,_,_,_,_,_,A',N',_,_,l',j',n',Y₁,C₁,Y₂,C₂,Z',_,_,_,band',gap,_,_,pz',nz',sup',
    _,_,nn,notCount,zz,t,q,h,u,v,tz,cell,_,av,ph,hu,uv,_⟩ := later e ce ne
  exact ⟨X,Q,e,o,K,L,E',H',x,m,z,p,y,m',z',p',n,X₁,B₁,X₂,B₂,n',Y₁,C₁,Y₂,C₂,
    R,Z,Z',A,N,A',N',l,j,l',j',t,q,h,u,v,ee,origin,solution,run,next,top,near,xz,
    high,least,yz,mp,nv,mn,sample,pr,rz,sup,sup',pz',zz,ze,nn,notCount,nz',band,band',gap,
    tz,cell,av,ph,hu,uv⟩

#print axioms thermal_mass_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
