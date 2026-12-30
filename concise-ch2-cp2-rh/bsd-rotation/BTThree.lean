import BTTake

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f m a s n q : X}

/-- The scan itself supplies a witness whenever its count is live. -/
theorem bt_pick (w : rw_marked Q e o f M D P) {H : X → Prop}
    (read : CountRead Q e o H m a s) :
    SameRow Q a o ∨ ∃ x, BQSeen Q e o H m x := by
  refine read (fun p j _ => SameRow Q j o ∨ ∃ x, BQSeen Q e o H p x)
    (fun _ _ _ _ jo _ => .inl jo) ?_
  intro p t j u k v hp prev pt step
  rcases step with ⟨hit,_⟩|⟨_,jk,_⟩
  · exact .inr ⟨t,rc_succ hp pt,roc_live w hp pt,
      ⟨o,rc_null am_refl,((an_group w).reversible.toProbeSum.zero (ra_origin w) t).2⟩,hit⟩
  rcases prev with jo|⟨x,hx,nx,xp,hit⟩
  · exact .inl (am_trans (am_rev jk) jo)
  exact .inr ⟨x,hx,nx,within_trans w xp ⟨e,count_one w,pt⟩,hit⟩

/-- Remove the three rows of one cycle. If a remaining row had a
    predecessor among the three, uniqueness would put that row in
    the same cycle. Following the other two edges backwards therefore
    gives a full cycle in the shorter tally. -/
theorem bt_three (w : rw_marked Q e o f M D P) {H : X → Prop} {V : X → X → Prop}
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (read : CountRead Q e o H m a s)
    (move : ∀ x y, H x → SameRow Q x y → H y)
    (one : ∀ x u y v, BQSeen Q e o H m x → BQSeen Q e o H m u →
      SameRow Q x u → V x y → V u v → SameRow Q y v)
    (orbit : ∀ x, BQSeen Q e o H m x → ∃ y z,
      BQSeen Q e o H m y ∧ BQSeen Q e o H m z ∧
      ¬ SameRow Q x y ∧ ¬ SameRow Q x z ∧ ¬ SameRow Q y z ∧
      V x y ∧ V y z ∧ V z x) : CountDvd Q e o q a := by
  have hn := rc_succ (count_one w) two
  have hq := rc_succ hn (an_swap w en)
  have nq := roc_live w hn (an_swap w en)
  let seen := fun (F : X → Prop) => BQSeen Q e o F m
  let stable := fun (F : X → Prop) => ∀ x y, F x → SameRow Q x y → F y
  let cut := fun (F : X → Prop) x t => F t ∧ ¬ SameRow Q t x
  have keep : ∀ F x, stable F → stable (cut F x) :=
    fun _ _ change u v h eq => ⟨change u v h.1 eq,fun vx => h.2 (am_trans eq vx)⟩
  let cycles := fun (F : X → Prop) => ∀ x, seen F x → ∃ y z,
    seen F y ∧ seen F z ∧ ¬ SameRow Q x y ∧ ¬ SameRow Q x z ∧ ¬ SameRow Q y z ∧
    V x y ∧ V y z ∧ V z x
  refine row_count_descent w (fun b => ∀ (F : X → Prop) l, CountRead Q e o F m b l →
    stable F → (∀ x, seen F x → seen H x) → cycles F → CountDvd Q e o q b)
    ?_ (count_read_counts w read).2.1 H s read move (fun _ h => h) orbit
  intro b _ ih F l scan change sub cycle
  rcases bt_pick w scan with bo|⟨x,hx⟩
  · exact cd_zero w hq bo
  obtain ⟨y,z,hy,hz,xy,xz,yz,vxy,vyz,vzx⟩ := cycle x hx
  obtain ⟨c,u,first,cb⟩ := bt_take (x:=x) w scan change hx
  have move₁ := keep F x change
  obtain ⟨d,v,second,dc⟩ := bt_take (x:=y) w first move₁
    ⟨hy.1,hy.2.1,hy.2.2.1,hy.2.2.2,fun yx => xy (am_rev yx)⟩
  have move₂ := keep (cut F x) y move₁
  obtain ⟨r,t,third,rd⟩ := bt_take (x:=z) w second move₂
    ⟨hz.1,hz.2.1,hz.2.2.1,⟨hz.2.2.2,fun zx => xz (am_rev zx)⟩,fun zy => yz (am_rev zy)⟩
  have rq := az_rotate w rd en (az_rotate w dc two cb)
  let G := cut (cut (cut F x) y) z
  have prior : ∀ i, seen G i → seen F i := by
    rintro i ⟨hi,ni,im,⟨⟨fi,_⟩,_⟩,_⟩
    exact ⟨hi,ni,im,fi⟩
  have back : ∀ i j, seen F i → V i j → G j → G i := by
    rintro i j hi vij ⟨⟨⟨_,jx⟩,jy⟩,jz⟩
    have old := sub i hi
    exact ⟨⟨⟨hi.2.2.2,fun ix => jy (one i x j y old (sub x hx) ix vij vxy)⟩,
      fun iy => jz (one i y j z old (sub y hy) iy vij vyz)⟩,
      fun iz => jx (one i z j x old (sub z hz) iz vij vzx)⟩
  refine cd_add w (ih r (count_read_counts w third).2.1 ⟨q,hq,nq,rq⟩ G t third
    (keep _ z move₂) (fun i h => sub i (prior i h)) ?_) (cd_self w hq) rq
  intro i hi
  obtain ⟨j,k,hj,hk,ij,ik,jk,vij,vjk,vki⟩ := cycle i (prior i hi)
  have gk := back k i hk vki hi.2.2.2
  have gj := back j k hj vjk gk
  exact ⟨j,k,⟨hj.1,hj.2.1,hj.2.2.1,gj⟩,⟨hk.1,hk.2.1,hk.2.2.1,gk⟩,ij,ik,jk,vij,vjk,vki⟩

#print axioms bt_pick
#print axioms bt_three
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
