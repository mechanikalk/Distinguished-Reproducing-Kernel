import BSpEarlier
import BSpLayer
import BSpEntry
import BSpMarked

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- The prime is fixed across the entire initial segment of layers.
    The exponent may change. -/
def BSpSame (Q : X → X → Prop) (e o : X) (F : X → X → Prop) (i p : X) : Prop :=
  ∀ l H, BORepeat Q e o F l H → Within Q e o l i → BSpRed Q e o H p

theorem bsp_same (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (one : F e e) (path : BORepeat Q e o F i G)
    (hp : CountPrime Q e o p) (red : BSpRed Q e o G p) : BSpSame Q e o F i p := by
  rintro l H old ⟨j,hj,lj⟩
  obtain ⟨I,more⟩ := bo_supply (F := H) hj
  have same := (bo_layers w src src path (bsp_join w old more lj) am_refl).mpr
    (fun n _ _ hn nn => src.2.2 n n _ _ hn nn am_refl)
  have data := (bo_layer w src old).2
  refine bsp_earlier w data (bk_unit w one old) hp more ?_
  obtain ⟨k,d,y,pow,nk,dy,r,hr,nr,yr⟩ := red
  obtain ⟨hd,nd⟩ := tally_input w ((multiplicity_power w hp pow p).1 am_refl)
  obtain ⟨x,dx⟩ := (bo_layer w data more).2.1 d hd nd
  exact ⟨k,d,x,pow,nk,dx,r,hr,nr,(ag_rows w (same d y x hd nd dy dx) am_refl am_refl).mp yr⟩

theorem bsp_witness (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (nj : ¬ SameRow Q j o) (fade : BOFades Q e o G j)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) :
    ∃ p, CountPrime Q e o p ∧ ¬ CountDvd Q e o p t ∧
      BSpSame Q e o (BUCoeff Q e o A B h) i p := by
  have hh := ((bu_mask w hA hB).2 h mask).1
  have src := bu_data w (bu_law w hA hB hh)
  have one : BUCoeff Q e o A B h e e := bu_start am_refl am_refl
  have data := (bo_layer w src path).2
  have unit := bk_unit w one path
  have small := bsp_layer w hA hB mask path fade ht nt
  have low := bsp_low w (bsp_rough_data w data ht nt) (bsp_rough_one w ht nt unit)
    nj small (count_one w) (am_one_live w)
  obtain ⟨n,x,hn,nz,avoid,nx,neg⟩ := bsp_entry w data unit ht nt low
  obtain ⟨p,k,d,y,hp,pn,pow,nk,dy,bad⟩ :=
    bsp_prime_factor w data unit (bsp_factor w hA hB hh path) hn nz nx neg
  exact ⟨p,hp,avoid p hp pn,bsp_same w src one path hp ⟨k,d,y,pow,nk,dy,bad⟩⟩

/-- Compare fixed rational marks with the full column, before
    choosing any finite set to discard. -/
def BSpMarked (Q : X → X → Prop) (e o A B h i : X) (H G : X → X → Prop) : Prop :=
  BVOutside Q e o (BSpColumn Q e o A B h i H G) ∧
  ∀ j, ¬ SameRow Q j o → BOFades Q e o G j →
    ∀ t, rc_count Q e o t → ¬ SameRow Q t o →
      ∃ p, CountPrime Q e o p ∧ ¬ CountDvd Q e o p t ∧
        BSpColumn Q e o A B h i H G p ∧ BSpSame Q e o (BUCoeff Q e o A B h) i p

theorem bsp_list (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (marks : BVList Q e o A B i H) : BSpMarked Q e o A B h i H G := by
  have columns := bsp_marked w hA hB mask nh path marks
  refine ⟨columns,?_⟩
  intro j nj fade t ht nt
  obtain ⟨u,hu,nu,read⟩ := bv_join w (bv_keep ht nt) columns
  obtain ⟨p,hp,pu,same⟩ := bsp_witness w hA hB mask path nj fade hu nu
  exact ⟨p,hp,(read p hp pu).1,(read p hp pu).2,same⟩

theorem bsp_pick (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (indep : BUIndependent Q e o A B i) :
    ∃ C H, BVPick Q e o A B i C H ∧ BSpMarked Q e o A B h i H G := by
  obtain ⟨C,chain⟩ := indep
  obtain ⟨H,pick⟩ := bv_pick chain
  exact ⟨C,H,pick,bsp_list w hA hB mask nh path (bv_forget w pick).2.1⟩

/-- The column test also works at arbitrary depth with the marks
    taken from one fixed adjoining. -/
theorem bsp_span (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (more : BUAdvance Q e o A B s) :
    ∃ C x, BUChain Q e o A B s C ∧ BULive Q e o A B x ∧ BUFree Q e o A B C x ∧
      ∀ i, rc_count Q e o i → ∃ H, BVList Q e o A B i H ∧
        (∀ a b, H a b → BUSpan Q e o A B C x a ∧ ¬ C a) ∧
        ∀ G, BORepeat Q e o (BUCoeff Q e o A B h) i G → BSpMarked Q e o A B h i H G := by
  obtain ⟨C,x,path,live,free,marks⟩ := bk_marks w more
  refine ⟨C,x,path,live,free,?_⟩
  intro i hi
  obtain ⟨H,list,inside⟩ := marks i hi
  exact ⟨H,list,inside,fun _ layer => bsp_list w hA hB mask nh layer list⟩

#print axioms BSpSame
#print axioms bsp_same
#print axioms bsp_witness
#print axioms BSpMarked
#print axioms bsp_list
#print axioms bsp_pick
#print axioms bsp_span
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
