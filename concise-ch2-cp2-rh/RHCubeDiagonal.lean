import RHInterior

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f i p q r b n m l z t : X}
variable {S : X → Prop} {K L : X → X → X → Prop}

/-- On the three edges of the cube, the complementary column contributes
    the correction l (m + z + 1) to the open continuant. The recorded
    cube value is therefore the diagonal trace on that path. -/
theorem cube_diagonal (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hp : PrimeEquation Q e o i p) (hq : PrimeEquation Q e o i q) (hr : PrimeEquation Q e o i r)
    (pn : NormAt Q e o p n) (qm : NormAt Q e o q m) (rl : NormAt Q e o r l)
    (reading : CubeReading Q e o S K L z p q r b n m l t) :
    PathTrace Q e o S K L z b t := by
  obtain ⟨y,k,path⟩ := reading.2.1
  obtain ⟨_,_,_,v,by',_,mz,ce,lv,tv⟩ := reading.2.2 y k path
  obtain ⟨a,_,_,_,_,pq,ar,fst,snd,third⟩ := path
  have pe := am_one_right w (gaussian_axis w hp.1)
  have qp := aq_comm w pq (gaussian_axis w hq.1)
  have ra := aq_comm w ar (gaussian_axis w hr.1)
  obtain ⟨_,_,pu,ph,one⟩ := packet_normalize w pin hi eq k' l' hp pn pe am_one_left am_one_left fst
  obtain ⟨_,_,av,aj,two⟩ := packet_normalize w pin hi eq k' l' hq qm qp pu ph snd
  obtain ⟨_,_,by'',_,three⟩ := packet_normalize w pin hi eq k' l' hr rl ra av aj third
  have ha := gaussian_mul w hi hp.1 hq.1 pq
  have na : ¬ SameRow Q a o := fun h => ((am_zero w pq).mp h).elim hp.2.1 hq.2.1
  have ep := edge_of_prime w pin hi eq k' l' hp (unit_one w hi).1 (am_one_live w) pe pn
  have pa := edge_of_prime w pin hi eq k' l' hq hp.1 hp.2.1 qp qm
  have ab := edge_of_prime w pin hi eq k' l' hr ha na ra rl
  obtain ⟨_,_,zu,_⟩ := id one
  have rz := ad_axis w zu
  have start : Columns Q e o S K L z e e e o e := fun _ base _ => base
  have head := columns_step start ep one (second_start w rz (norm_aligned w pn))
  obtain ⟨u,h,middle⟩ := norm_step_total w rz (norm_aligned w qm) e e
  obtain ⟨_,_,last⟩ := norm_step_total w rz (norm_aligned w rl) u h
  have cols := columns_step (columns_step head pa two middle) ab three last
  have lc := am_move w lv am_refl (am_rev (continuant_first w middle mz ce)) am_refl
  have endrow := am_congr w by' by'' am_refl am_refl
  exact ⟨_,_,_,_,cols,(last_diagonal w last).mpr
    ⟨v,lc,(ag_rows w am_refl am_refl endrow).mp tv⟩⟩

#print axioms cube_diagonal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
