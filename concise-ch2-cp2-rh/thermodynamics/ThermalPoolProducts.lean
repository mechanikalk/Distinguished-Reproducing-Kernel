import ThermalPoolRefine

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

/-- On arbitrary measured factorizations of both ratios the gap
    between the weighted endpoints is exactly the sum of two products.
    Splitting either ratio into two factors above one suffices. -/
theorem thermal_pool_products (w : rw_marked Q e o f M D P)
    (pa : ro_positive Q e o a) (pb : ro_positive Q e o b)
    (cx : RadialCell Q e o x q r) (cy : RadialCell Q e o y s t)
    (aq : am_mul Q e o a q z) (bt : am_mul Q e o b t z)
    (cc : RadialCell Q e o c A B) (dd : RadialCell Q e o d C E) (cd : am_mul Q e o c d x)
    (gg : RadialCell Q e o g F G) (hh : RadialCell Q e o h H J) (gh : am_mul Q e o g h y) :
    ∃ l u v k i j I N p m D',
      RadialBand Q e o x l u ∧ RadialBand Q e o y v k ∧
      IntrinsicSum Q A C l ∧ IntrinsicSum Q G J k ∧
      am_mul Q e o A C i ∧ am_mul Q e o G J j ∧
      am_mul Q e o a i I ∧ am_mul Q e o b j N ∧
      am_mul Q e o a l p ∧ am_mul Q e o b k m ∧
      IntrinsicSum Q z I p ∧ IntrinsicSum Q m N z ∧
      IntrinsicSum Q I N D' ∧ IntrinsicSum Q m D' p ∧
      ((ro_less Q e o e c ∧ ro_less Q e o e d) ∨
       (ro_less Q e o e g ∧ ro_less Q e o e h) → ro_positive Q e o D' ∧ ro_less Q e o m p) := by
  obtain ⟨l,u,i,_,xl,al,_,ac,_,qi,_,ni,_,pos⟩ := thermal_pool_refine w cx cc dd cd
  obtain ⟨v,k,_,j,yk,_,gj,_,gJ,_,kj,_,nj,pos'⟩ := thermal_pool_refine w cy gg hh gh
  obtain ⟨I,ai,_⟩ := am_total w (ad_axis w aq) i
  obtain ⟨N,bj,_⟩ := am_total w (ad_axis w bt) j
  obtain ⟨p,ap,_⟩ := am_total w (ad_axis w aq) l
  obtain ⟨m,bm,_⟩ := am_total w (ad_axis w bt) k
  have zi := ag_distrib w qi aq ai ap
  have mn := ag_distrib w kj bm bj bt
  obtain ⟨D',md⟩ := (an_group w).reversible.onto m p
  have delta := az_difference w zi md mn
  refine ⟨l,u,v,k,i,j,I,N,p,m,D',xl,yk,al,gj,ac,gJ,ai,bj,ap,bm,zi,mn,delta,md,?_⟩
  intro split
  have pd : ro_positive Q e o D' := by
    rcases split with ⟨ec,ed⟩ | ⟨eg,eh⟩
    · exact ro_rise w (ro_product w pb.1 nj bj) (ro_times w pa (pos ec ed).1 ai) (an_swap w delta)
    exact ro_rise w (ro_product w pa.1 ni ai) (ro_times w pb (pos' eg eh).2 bj) delta
  exact ⟨pd,D',pd,md⟩

#print axioms thermal_pool_products
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
