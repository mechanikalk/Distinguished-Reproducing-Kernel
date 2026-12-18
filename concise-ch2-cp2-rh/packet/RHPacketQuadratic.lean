import RHPacketInertia
import RHIndexMatrix

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool} {A B C U V W : X × X}
variable {ι : Type} {α β : ι} {I : ι → Prop}
variable {H : (ι → X → Prop) → X → Prop} {Y : ι → X × X}

variable {F G J : ι → ι → X → Prop} {R S : ι → X → Prop}

/-- A packet of scalars, with one value per index up to row equality. -/
def PacketVector (Q : X → X → Prop) (e : X) {ι : Type} (I : ι → Prop)
    (R : ι → X → Prop) :=
  (∀ i, I i → ∃ x, R i x) ∧ (∀ i x, I i → R i x → Aligned Q e x) ∧
  ∀ i x y, I i → R i x → R i y → SameRow Q x y

/-- The finite sum of cᵢ conjugate(cⱼ) Fᵢⱼ. Both sums use the
    same enumeration and no function selecting intermediate values. -/
def PacketQuadratic (Q : X → X → Prop) (e o : X) {ι : Type}
    (H : (ι → X → Prop) → X → Prop) (R : ι → X → Prop) (F : ι → ι → X → Prop) (t : X) :=
  H (fun i => H (fun j z => ∃ x y p a b, R i x ∧ R j y ∧ am_star Q e o y p ∧
    am_mul Q e o x p a ∧ F i j b ∧ am_mul Q e o a b z)) t

/-- Existence of a nonnegative reading for each coefficient vector.
    Uniqueness for single-valued matrices is proved separately. -/
def PacketPositive (Q : X → X → Prop) (e o : X) {ι : Type}
    (I : ι → Prop) (H : (ι → X → Prop) → X → Prop) (F : ι → ι → X → Prop) :=
  ∀ R, PacketVector Q e I R → ∃ t, PacketQuadratic Q e o H R F t ∧ ro_real_square Q e o t

theorem packet_single (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (coeff : PacketVector Q e I R)
    (one : ∀ i j a b, I i → I j → F i j a → F i j b → SameRow Q a b)
    (p : PacketQuadratic Q e o H R F a) (q : PacketQuadratic Q e o H R F b) :
    SameRow Q a b := by
  unfold PacketQuadratic at p q
  refine index_single w sum ?_ p q
  intro i _ _ hi a b
  refine index_single w sum ?_ a b
  rintro j _ _ hj ⟨_,_,_,_,_,x,y,s,r,h,m⟩ ⟨_,_,_,_,_,u,v,t,l,g,n⟩
  have d := coeff.2.2
  exact am_congr w m n (am_congr w r l (d i _ _ hi x u)
    (am_star_congr w s t (d j _ _ hj y v))) (one i j _ _ hi hj h g)

/-- The constant unit table gives exactly the norm of the coefficient sum. -/
theorem packet_unit (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (sum : IndexSum Q o I H) : PacketPositive Q e o I H (fun _ _ r => r = e) := by
  intro R coeff
  obtain ⟨a,ha⟩ := index_total w sum coeff.1
  have ra := index_axis w sum coeff.2.1 ha
  obtain ⟨n,hn⟩ := scalar_norm w ra
  refine ⟨n,?_,ro_diag w (norm_pair_axis w hn)⟩
  obtain ⟨b,ab,prod⟩ := hn
  have rb := am_star_axis w (am_star_rev w ab)
  have hb := index_star (v':=fun j p => ∃ y, R j y ∧ am_star Q e o y p)
    w pin sum ha ab coeff.2.1 (fun _ y _ _ h s => ⟨y,h,s⟩)
  unfold PacketQuadratic
  refine index_mul w pin sum ha (aq_comm w prod rb) ?_
  intro i x _ hi hx bx
  refine index_mul w pin sum hb (aq_comm w bx (coeff.2.1 i x hi hx)) ?_
  rintro j p z _ ⟨y,hy,yp⟩ xp
  exact ⟨x,y,p,z,e,hx,hy,yp,xp,rfl,am_one_right w
    (am_closed w xp (am_star_axis w (am_star_rev w yp)))⟩

theorem packet_add (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (sum : IndexSum Q o I H) (p : PacketPositive Q e o I H F)
    (q : PacketPositive Q e o I H G)
    (add : ∀ i j a b t, I i → I j → F i j a → G i j b → IntrinsicSum Q a b t → J i j t) :
    PacketPositive Q e o I H J := by
  intro R coeff
  obtain ⟨a,ha,pa⟩ := p R coeff
  obtain ⟨b,hb,pb⟩ := q R coeff
  have all := (an_group w).reversible.toProbeSum.total
  obtain ⟨t,ab⟩ := all a b
  refine ⟨t,?_,ro_add w pa pb ab⟩
  unfold PacketQuadratic at *
  refine index_map sum (index_add w pin sum ha hb ab) ?_
  rintro i _ hi ⟨_,_,h,k,l⟩
  refine index_map sum (index_add w pin sum h k l) ?_
  rintro j z hj ⟨r,s,⟨x,y,p,a,u,hx,hy,yp,xp,hu,au⟩,⟨_,_,_,_,v,hb,hc,cd,bd,hv,bv⟩,rs⟩
  have d := coeff.2.2
  have eq := am_congr w bd xp (d i _ _ hi hb hx) (am_star_congr w cd yp (d j _ _ hj hc hy))
  have av := am_move w bv eq am_refl am_refl
  obtain ⟨k,uv⟩ := all u v
  obtain ⟨g,ak,_⟩ := am_total w (ad_axis w au) k
  have gz := (an_group w).single (ag_distrib w uv au av ak) rs
  exact ⟨x,y,p,a,k,hx,hy,yp,xp,add i j _ _ _ hi hj hu hv uv,am_move w ak am_refl am_refl gz⟩

#print axioms PacketVector
#print axioms PacketQuadratic
#print axioms PacketPositive
#print axioms packet_single
#print axioms packet_unit
#print axioms packet_add
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
