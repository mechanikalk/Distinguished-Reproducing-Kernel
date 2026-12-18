import RHWindowFloor

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}
variable {A B C E F G H I J N R T U V W Y Z : X}

variable {α β γ δ μ ν ξ η ρ σ : X}

/-- The norm-two band reaches m=2. The point 2+i gives trace
    four at norm five, hence the norm-five band starts at or below
    m=2. Together they cover the full interval through (√5+1)². -/
theorem window_overlap (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (scale : RadiusScale Q e o α β γ μ) :
    ∃ p q ν b y H, IntrinsicSum Q e i p ∧ PrimeEquation Q e o i p ∧
      NormAt Q e o p μ ∧ IntrinsicSum Q μ i q ∧ PrimeEquation Q e o i q ∧
      NormAt Q e o q ν ∧ (∃ t, IntrinsicSum Q μ μ t ∧ IntrinsicSum Q t e ν) ∧
      ro_positive Q e o b ∧ am_mul Q e o b b ν ∧ IntrinsicSum Q b e y ∧ am_mul Q e o y y H ∧
    ∀ s a d m, IntrinsicSum Q s a e → IntrinsicSum Q a d s → NormAt Q e o d m →
      WindowLe Q e o m H →
      ((PrimeBand Q e o μ s ∨ PrimeBand Q e o ν s) ↔ (Critical Q e o s ∧ WindowLe Q e o γ m)) ∧
      ((∃ r n, PrimeEquation Q e o i r ∧ NormAt Q e o r n ∧ PrimeBand Q e o n s) ↔
        (Critical Q e o s ∧ WindowLe Q e o γ m)) := by
  have group := an_group w
  have total := group.reversible.toProbeSum.total
  obtain ⟨two,ea,bb,aa,pa,pb,_⟩ := id scale
  obtain ⟨p,_,ei,two',⟨a',star,prod⟩,atom⟩ := first_atom w hi
  have hp := (prime_iff_atom w hi).mpr atom
  have pn : NormAt Q e o p μ :=
    ⟨a',star,am_move w prod am_refl am_refl (group.single two' two)⟩
  obtain ⟨l,dbl⟩ := total β β
  obtain ⟨v,ne⟩ := total μ e
  obtain ⟨h,high⟩ := total v l
  have one := am_one_right w (ad_axis w bb)
  have low := an_swap w (powers_center w pb bb am_star_one am_one_left ea
    (show NormAt Q e o α γ from ⟨α,ro_self w pa.1,aa⟩) one one dbl ne)
  have mh := window_trans w (show WindowLe Q e o μ v from ⟨e,(ro_unit w).1,ne⟩)
    (show WindowLe Q e o v h from ⟨l,ro_add w pb.1 pb.1 dbl,high⟩)
  obtain ⟨q,_,ν,k,ee,ni,nn,five,qn,hq⟩ := prime_five w hi
  have same := group.single ee two
  have four := (ag_rows w same same am_refl).mp nn
  have mi := (ag_rows w same am_refl am_refl).mp ni
  obtain ⟨b,L',V',G',H,_,y,P',B',dbl',ve,low',high',_,_,by',yy⟩ := window_frame w hi hq qn
  obtain ⟨a,qa,qa'⟩ := id qn
  obtain ⟨_,sum⟩ := total q a
  have ss := gaussian_trace w hi (.inl (rc_succ (count_one w) two)) (.inl (count_one w))
    (am_one_right w (turn_axis w hi)) mi qa sum
  have split := (ag_rows w am_refl am_refl (group.single ss four)).mp sum
  obtain ⟨δ,pδ,dl⟩ := powers_real_bound w P' B' qa qa' split dbl'
  have gm : WindowLe Q e o G' μ :=
    ⟨δ,pδ,az_difference w (an_swap w low') (az_rotate w five two ve) dl⟩
  refine ⟨p,q,ν,b,y,H,ei,hp,pn,mi,hq,qn,⟨k,four,five⟩,P',B',by',yy,?_⟩
  intro s a d m sa ad dn up
  have pair : (PrimeBand Q e o μ s ∨ PrimeBand Q e o ν s) → (∃ r n, PrimeEquation Q e o i r ∧ NormAt Q e o r n ∧ PrimeBand Q e o n s) :=
    fun h => h.elim (fun t => ⟨p,μ,hp,pn,t⟩) (fun t => ⟨q,ν,hq,qn,t⟩)
  have necessary : (∃ r n, PrimeEquation Q e o i r ∧ NormAt Q e o r n ∧ PrimeBand Q e o n s) →
      (Critical Q e o s ∧ WindowLe Q e o γ m) := fun ⟨_,_,hr,rn,band⟩ => window_minimum w hi scale hr rn sa ad dn band
  have sufficient : (Critical Q e o s ∧ WindowLe Q e o γ m) → (PrimeBand Q e o μ s ∨ PrimeBand Q e o ν s) := by
    rintro ⟨line,lo⟩
    have first := (window_iff w (powers_norm w hi hp pn).1 pb bb dbl ne low high sa ad dn).mpr
    have last := (window_iff w (powers_norm w hi hq qn).1 P' B' dbl' ve low' high' sa ad dn).mpr
    rcases ro_total w (ro_self w (ro_diag w (norm_pair_axis w dn)))
        (ro_self w (ro_product w pb.1 pb.1 bb)) with eq|⟨x,px,mx⟩|⟨x,px,ux⟩
    · exact .inl (first ⟨line,lo,window_trans w ⟨o,ro_zero,(rc_add_zero w am_refl).mpr eq⟩ mh⟩)
    · exact .inl (first ⟨line,lo,window_trans w ⟨x,px.1,mx⟩ mh⟩)
    exact .inr (last ⟨line,window_trans w gm ⟨x,px.1,ux⟩,up⟩)
  exact ⟨⟨fun h => necessary (pair h),sufficient⟩,⟨necessary,fun h => pair (sufficient h)⟩⟩

#print axioms window_overlap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
