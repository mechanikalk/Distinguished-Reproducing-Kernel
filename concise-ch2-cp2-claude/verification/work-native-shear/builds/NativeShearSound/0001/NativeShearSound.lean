import NativeShearBase

/-! The grid formula obeys the four column moves. Expansion of a
shear adds the same term to both products in the difference. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}


variable {d : X}

theorem scaled_axes (p : Spine Q e f o) (gx : Grid Q e f a b x)
    (sc : ProjectiveScale Q e k x u) :
    ∃ i j, Times Q e f k a i ∧ Times Q e f k b j ∧ Grid Q e f i j u := by
  obtain ⟨_,_,_,_,_,g,ka,kb,gu⟩ := (p.incidence.projective_scale p.moves _ _ _).mp sc
  obtain ⟨rfl,rfl⟩ := p.incidence.coords p.moves gx g (fun _ => Iff.rfl)
  exact ⟨_,_,ka,kb,gu⟩

theorem scaled_value (p : Spine Q e f o) (rz : Radial Q e z)
    (sc : ProjectiveScale Q e k z t) : Times Q e f k z t := by
  obtain ⟨_,_,kz,ko,gt⟩ := scaled_axes p (p.row_zero rz) sc
  obtain rfl := p.incidence.rays.single ko (p.times_zero_right sc.1)
  exact (p.incidence.strip _ _ _ p.origin gt).symm ▸ kz

theorem column_axes (p : Spine Q e f o) (gx : Grid Q e f a b x)
    (gy : Grid Q e f c d y) (col : AlongColumn Q e x y u) :
    ∃ k i j l n, Times Q e f k c i ∧ Times Q e f k d j ∧
      Plus Q e f a i l ∧ Plus Q e f b j n ∧ Grid Q e f l n u := by
  obtain ⟨_,_,sc,add⟩ := col
  obtain ⟨_,_,kc,kd,gw⟩ := scaled_axes p gy sc
  obtain ⟨_,_,_,_,_,_,g,g',ai,bj,gu⟩ :=
    (p.incidence.intrinsic_sum p.moves _ _ _).mpr add
  obtain ⟨rfl,rfl⟩ := p.incidence.coords p.moves gx g (fun _ => Iff.rfl)
  obtain ⟨rfl,rfl⟩ := p.incidence.coords p.moves gw g' (fun _ => Iff.rfl)
  exact ⟨_,_,_,_,_,kc,kd,ai,bj,gu⟩

theorem common_difference (p : Spine Q e f o) (sub : Difference Q e f r s z)
    (rk : Plus Q e f r k u) (sk : Plus Q e f s k v) : Difference Q e f u v z := by
  have m := Seed.moves p.incidence p.moves
  have rz := ((p.incidence.projective_plus p.moves _ _ _).mpr sub).2.1
  obtain ⟨_,vz⟩ := m.sum_exists p.origin sk.1 rz
  exact p.plus_assoc (m.commute p.origin sk) sub vz (m.commute p.origin rk) ▸ vz

theorem area_scale_first (p : Spine Q e f o) (ar : Area Q e f x y z)
    (sc : ProjectiveScale Q e k x u) (val : ProjectiveScale Q e k z t) :
    Area Q e f u y t := by
  obtain ⟨_,_,_,_,_,_,gx,gy,ad,bc,sub⟩ := ar
  obtain ⟨_,_,ka,kb,gu⟩ := scaled_axes p gx sc
  have kz := scaled_value p ((p.incidence.projective_plus p.moves _ _ _).mpr sub).2.1 val
  obtain ⟨_,kr⟩ := p.product sc.1 (product_axis ad)
  obtain ⟨_,ks⟩ := p.product sc.1 (product_axis bc)
  exact ⟨_,_,_,_,_,_,gu,gy,p.associate ka ad kr,p.associate kb bc ks,p.left_dist sub ks kz kr⟩

theorem area_scale_second (p : Spine Q e f o) (comm : Abelian Q e f)
    (ar : Area Q e f x y z) (sc : ProjectiveScale Q e k y v)
    (val : ProjectiveScale Q e k z t) : Area Q e f x v t := by
  obtain ⟨_,_,_,_,_,_,gx,gy,ad,bc,sub⟩ := ar
  obtain ⟨_,_,kc,kd,gv⟩ := scaled_axes p gy sc
  have kz := scaled_value p ((p.incidence.projective_plus p.moves _ _ _).mpr sub).2.1 val
  obtain ⟨_,kr⟩ := p.product sc.1 (product_axis ad)
  obtain ⟨_,ks⟩ := p.product sc.1 (product_axis bc)
  exact ⟨_,_,_,_,_,_,gx,gv,comm (p.associate kd (comm ad) kr),
    comm (p.associate kc (comm bc) ks),p.left_dist sub ks kz kr⟩

theorem area_shear_first (p : Spine Q e f o) (comm : Abelian Q e f)
    (ar : Area Q e f x y z) (col : AlongColumn Q e x y u) :
    Area Q e f u y z := by
  obtain ⟨_,_,_,_,_,_,gx,gy,ad,bc,sub⟩ := ar
  obtain ⟨_,_,_,_,_,kc,kd,ai,bj,gu⟩ := column_axes p gx gy col
  obtain ⟨_,cd⟩ := p.product gy.1 gy.2.1
  obtain ⟨_,mul⟩ := p.product (product_axes kc).1 (product_axis cd)
  obtain ⟨_,ld⟩ := p.product gu.1 gy.2.1
  obtain ⟨_,nc⟩ := p.product gu.2.1 gy.1
  exact ⟨_,_,_,_,_,_,gu,gy,ld,nc,common_difference p sub
    (p.right_dist ai ad (p.associate kc cd mul) ld)
    (p.right_dist bj bc (p.associate kd (comm cd) mul) nc)⟩

theorem area_shear_second (p : Spine Q e f o) (comm : Abelian Q e f)
    (ar : Area Q e f x y z) (col : AlongColumn Q e y x v) :
    Area Q e f x v z := by
  obtain ⟨_,_,_,_,_,_,gx,gy,ad,bc,sub⟩ := ar
  obtain ⟨_,_,_,_,_,ka,kb,ci,dj,gv⟩ := column_axes p gy gx col
  obtain ⟨_,ab⟩ := p.product gx.1 gx.2.1
  obtain ⟨_,mul⟩ := p.product (product_axes ka).1 (product_axis ab)
  obtain ⟨_,an⟩ := p.product gx.1 gv.2.1
  obtain ⟨_,bl⟩ := p.product gx.2.1 gv.1
  exact ⟨_,_,_,_,_,_,gx,gv,an,bl,common_difference p sub
    (p.left_dist dj ad (comm (p.associate kb (comm ab) mul)) an)
    (p.left_dist ci bc (comm (p.associate ka ab mul)) bl)⟩

theorem area_stable (p : Spine Q e f o) (c : Abelian Q e f) :
    StablePair Q e f (Area Q e f) :=
  ⟨unit_area p,area_scale_first p,area_scale_second p c,
    area_shear_first p c,area_shear_second p c⟩

#print axioms scaled_axes
#print axioms scaled_value
#print axioms column_axes
#print axioms common_difference
#print axioms area_scale_first
#print axioms area_scale_second
#print axioms area_shear_first
#print axioms area_shear_second
#print axioms area_stable
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
