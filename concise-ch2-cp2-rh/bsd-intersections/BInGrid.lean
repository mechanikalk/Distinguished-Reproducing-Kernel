import BInRead
import BInPoles

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I V : X → X → Prop} {A B E J N R S T U W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- With the depth fixed by the previous endpoint, the next
    endpoint recovers the signed prime label from the same three sums. -/
theorem bin_label (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (xe : SameRow Q x e) (known : ∃ u, BInLinear Q e o a j x y u ∧ am_mul Q e o p u z)
    (other : BInLinear Q e o b j x y v) (pv : am_mul Q e o p v z) :
    SameRow Q b a := by
  obtain ⟨u,⟨c,d,ax,jy,cd⟩,pu⟩ := known
  obtain ⟨r,s,bx,js,rs⟩ := other
  have vu := (am_cancel w hp.2.1 pv pu).mpr am_refl
  have sd := am_congr w js jy am_refl am_refl
  have rc := (an_group w).cancel ((ag_rows w sd am_refl vu).mp (an_swap w rs))
    (an_swap w cd) am_refl
  have rb := am_congr w bx (am_one_right w (ad_axis w bx)) am_refl xe
  have ca := am_congr w ax (am_one_right w (ad_axis w ax)) am_refl xe
  exact am_trans (am_rev rb) (am_trans rc ca)

/-- At one prime, keep the actual pole corners and read the two
    multipliers from the same curve. Here t counts all vertices, r is
    the preceding threshold, and j is the number of adjoinings. -/
def BInGrid (Q : X → X → Prop) (e o A B h j r t : X)
    (V G : X → X → Prop) (p : X) : Prop :=
  ∃ b c d N a u, am_mul Q e o p p b ∧ CountRead Q e o (BVLeft Q e o A B p V) b c d ∧
    BUCount Q e o A B p N ∧ IntrinsicSum Q c t N ∧ BUCoeff Q e o A B h p a ∧
    IntrinsicSum Q e p u ∧ IntrinsicSum Q N a u ∧
    (∀ m R x y z, rc_count Q e o m →
      BInFace Q e o p (BInPass Q e o G) (BODiv Q e o G) m R x y z →
      ∃ v, BInLinear Q e o a j x y v ∧ am_mul Q e o p v z) ∧
    (∃ R x y z, BInFace Q e o p (BInPass Q e o G) (BODiv Q e o G) r R x y z ∧
      SameRow Q x o ∧ SameRow Q y e ∧ am_mul Q e o p j z ∧
      ∀ b k v, BInLinear Q e o b k x y v → am_mul Q e o p v z → SameRow Q k j) ∧
    ∃ R x y z, BInFace Q e o p (BInPass Q e o G) (BODiv Q e o G) t R x y z ∧
      SameRow Q x e ∧ ∀ b v, BInLinear Q e o b j x y v → am_mul Q e o p v z → SameRow Q b a

theorem bin_grid (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (pow : rpow_at Q e o n i r) (hp : CountPrime Q e o p)
    (grid : BCuGrid Q e o A B h t V p)
    (powt : rpow_at Q e o n j t) (first : BInFirst Q e o (BInPass Q e o G) t)
    (read : BInRead Q e o n i j (BUCoeff Q e o A B h) G) :
    BInGrid Q e o A B h j r t V G p := by
  obtain ⟨keep,b,c,d,N,pp,cells,card,ct,_⟩ := grid
  have law := bu_reading w hA hB mask
  obtain ⟨a,pa⟩ := law.1.1 p hp.1 hp.2.1
  obtain ⟨u,ep⟩ := (an_group w).reversible.toProbeSum.total e p
  have start : BORepeat Q e o (BUCoeff Q e o A B h) o (BUCoeff Q e o A B h) :=
    bo_begin am_refl
  have label := (law.2.2.2 o _ start).2.2.1 p N u u a hp keep card ep
    ((rc_add_zero w am_refl).mpr am_refl) pa
  obtain ⟨_,ee,_,div⟩ := ((bu_mask w hA hB).2 h mask).2.1
  have diff : ¬ SameRow Q n p :=
    fun np => keep (cd_move w div (am_trans ((an_group w).single ee two) np) am_refl)
  obtain ⟨_,all,visible⟩ := read p a hp pa
  have hr := (tally_input w ((multiplicity_power w prime pow n).1 am_refl)).1
  obtain ⟨R,x,y,z,hit⟩ := (all r hr).1
  have ht := (tally_input w ((multiplicity_power w prime powt n).1 am_refl)).1
  obtain ⟨S,l,v,k,hit'⟩ := (all t ht).1
  have le := (bin_rough_first w prime powt hp diff first).2 l hit'.2.1
  exact ⟨b,c,d,N,a,u,pp,cells,card,ct,pa,ep,label,
    fun m R x y z hm => (all m hm).2 R x y z,⟨R,x,y,z,hit,visible diff r pow R x y z hit⟩,
    S,l,v,k,hit',le,fun _ _ => bin_label w hp le ((all t ht).2 S l v k hit')⟩

#print axioms bin_label
#print axioms BInGrid
#print axioms bin_grid
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
