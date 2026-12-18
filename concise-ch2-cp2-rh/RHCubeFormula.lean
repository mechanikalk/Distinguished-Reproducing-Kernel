import RHPrimeCube
import RHContinuant

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f i p q r n m l b z u h y j k : X}
variable {K L : X → X → X → Prop} {S : X → Prop}

/-- With p = n + z + 1 and q = m + z + 1, the scaled amplitude
    satisfies Y + n = q p. -/
def ContinuantTwo (Q : X → X → Prop) (e o n m z Y : X) : Prop :=
  ∃ a p b q u, IntrinsicSum Q n z a ∧ IntrinsicSum Q a e p ∧
    IntrinsicSum Q m z b ∧ IntrinsicSum Q b e q ∧
    am_mul Q e o q p u ∧ IntrinsicSum Q Y n u

/-- A third coefficient r = l + z + 1 gives Y + (n r + m p) = r (q p). -/
def ContinuantThree (Q : X → X → Prop) (e o n m l z Y : X) : Prop :=
  ∃ a p b q c r d s t u g, IntrinsicSum Q n z a ∧ IntrinsicSum Q a e p ∧
    IntrinsicSum Q m z b ∧ IntrinsicSum Q b e q ∧
    IntrinsicSum Q l z c ∧ IntrinsicSum Q c e r ∧
    am_mul Q e o n r d ∧ am_mul Q e o m p s ∧ IntrinsicSum Q d s t ∧
    am_mul Q e o q p u ∧ am_mul Q e o r u g ∧ IntrinsicSum Q Y t g

/-- A realized step already supplies the scalar status of both
    inputs needed to form its continuant coefficient. -/
theorem continuant_coefficient (w : rw_marked Q e o f M D P)
    (step : NormStep Q e o z n u h y j) :
    Aligned Q e n ∧ ∃ a p, Aligned Q e p ∧ IntrinsicSum Q n z a ∧ IntrinsicSum Q a e p := by
  obtain ⟨_,_,zu,_,nu,_⟩ := step
  obtain ⟨a,ra,nz,_⟩ := ah_sum w (ad_axis w nu) (ad_axis w zu)
  obtain ⟨p,rp,ae,_⟩ := ah_sum w ra am_unit
  exact ⟨ad_axis w nu,a,p,rp,nz,ae⟩

/-- Normalize both actual steps of the diamond in the given order. -/
theorem diamond_formula (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hp : PrimeEquation Q e o i p) (hq : PrimeEquation Q e o i q)
    (pn : NormAt Q e o p n) (qm : NormAt Q e o q m)
    (qp : am_mul Q e o q p b) (path : Via Q e o S K L z p b y k) :
    ∃ Y, am_mul Q e o b y Y ∧ ContinuantTwo Q e o n m z Y := by
  obtain ⟨_,_,fst,snd⟩ := path
  obtain ⟨_,_,pu,ph,one⟩ := packet_normalize w pin hi eq k' l' hp pn
    (am_one_right w (gaussian_axis w hp.1)) am_one_left am_one_left fst
  obtain ⟨Y,_,by',_,two⟩ := packet_normalize w pin hi eq k' l' hq qm qp pu ph snd
  obtain ⟨rn,a,P₁,_,nz,ae⟩ := continuant_coefficient w one
  obtain ⟨_,c,P₂,r₂,mz,ce⟩ := continuant_coefficient w two
  obtain ⟨u,mult,_⟩ := am_total w r₂ P₁
  have first := am_rev (continuant_first w one nz ae)
  exact ⟨Y,by',a,P₁,c,P₂,u,nz,ae,mz,ce,mult,continuant w mz ce one two
    (am_one_right w rn) (am_move w mult am_refl first am_refl)⟩

/-- Every realization of an ordered three-step path satisfies the
    continuant with the same three norms and the same shift. -/
theorem cube_formula (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hp : PrimeEquation Q e o i p) (hq : PrimeEquation Q e o i q)
    (hr : PrimeEquation Q e o i r) (pn : NormAt Q e o p n)
    (qm : NormAt Q e o q m) (rl : NormAt Q e o r l)
    (path : CubePath Q e o S K L z p q r b y k) :
    ∃ Y, am_mul Q e o b y Y ∧ ContinuantThree Q e o n m l z Y := by
  obtain ⟨_,_,_,_,_,pq,ar,fst,snd,third⟩ := path
  obtain ⟨_,_,pu,ph,one⟩ := packet_normalize w pin hi eq k' l' hp pn
    (am_one_right w (gaussian_axis w hp.1)) am_one_left am_one_left fst
  obtain ⟨_,_,av,aj,two⟩ := packet_normalize w pin hi eq k' l' hq qm
    (aq_comm w pq (gaussian_axis w hq.1)) pu ph snd
  obtain ⟨Y,_,by',_,three⟩ := packet_normalize w pin hi eq k' l' hr rl
    (aq_comm w ar (gaussian_axis w hr.1)) av aj third
  obtain ⟨rn,a,P₁,_,nz,ae⟩ := continuant_coefficient w one
  obtain ⟨rm,c,P₂,r₂,mz,ce⟩ := continuant_coefficient w two
  obtain ⟨_,f',P₃,r₃,lz,fe⟩ := continuant_coefficient w three
  obtain ⟨d,nr,_⟩ := am_total w rn P₃
  obtain ⟨s,mp,_⟩ := am_total w rm P₁
  obtain ⟨t,ds⟩ := (an_group w).reversible.toProbeSum.total d s
  obtain ⟨u,qp,_⟩ := am_total w r₂ P₁
  obtain ⟨g,ru,_⟩ := am_total w r₃ u
  exact ⟨Y,by',a,P₁,c,P₂,f',P₃,d,s,t,u,g,nz,ae,mz,ce,lz,fe,nr,mp,ds,qp,ru,
    continuant_three w one two three nz ae mz ce lz fe nr mp ds qp ru⟩

#print axioms continuant_coefficient
#print axioms diamond_formula
#print axioms cube_formula
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
