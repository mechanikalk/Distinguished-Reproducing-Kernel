import BMvExchange
import BMvRead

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- At a common family of primes a free and a dependent point on
    one cubic have different positions but the same signed readings,
    with an output at *every* positive endpoint. -/
def BMvPair (Q : X → X → Prop) (e o : X) : Prop :=
  ∃ j B h x y a G, IntrinsicSum Q e e j ∧ hs_cube Q e o j B ∧
    Whole Q e o B ∧ BUMask Q e o o B h ∧ ¬ SameRow Q h o ∧
    BUPoint Q e o o B x y ∧ BUFree Q e o o B (fun _ => False) x ∧
    BUPoint Q e o o B a o ∧ ¬ BUFree Q e o o B (fun _ => False) a ∧
    BORepeat Q e o (BUCoeff Q e o o B h) e G ∧
    ∀ t, rc_count Q e o t → ¬ SameRow Q t o →
      ∃ p b c r v, CountPrime Q e o p ∧ ¬ CountDvd Q e o p t ∧ ¬ CountDvd Q e o p h ∧
        BARead Q e o o B p (BVInsert Q (fun _ _ => False) x y) b r ∧
        BARead Q e o o B p (BVInsert Q (fun _ _ => False) a o) c v ∧
        SameRow Q b c ∧ ¬ SameRow Q r v ∧
        ∀ n, rc_count Q e o n → ¬ SameRow Q n o →
          (∃ u, BMvRead Q e o o B p e (BVInsert Q (fun _ _ => False) x y) G n u) ∧
          ∀ u, BMvRead Q e o o B p e (BVInsert Q (fun _ _ => False) x y) G n u ↔
            BMvRead Q e o o B p e (BVInsert Q (fun _ _ => False) a o) G n u

theorem bmv_pair_read (w : rw_marked Q e o f M D P) (pair : BClPair Q e o) : BMvPair Q e o := by
  obtain ⟨j,B,h,x,y,a,two,cube,hB,mask,nh,pt,free,stop,no,_,⟨G,path⟩,both⟩ := pair
  have zero : Whole Q e o o := .inl (rc_null am_refl)
  have hh := ((bu_mask w zero hB).2 h mask).1
  refine ⟨j,B,h,x,y,a,G,two,cube,hB,mask,nh,pt,free,stop,no,path,?_⟩
  intro t ht nt
  obtain ⟨p,hp,pt',keep,_,_,check,_,b,c,r,v,left,right,same,diff⟩ := (both G path).2 t ht nt
  refine ⟨p,b,c,r,v,hp,pt',keep,left,right,same,diff,?_⟩
  intro n hn nn
  refine ⟨?_,fun _ => bmv_exchange w left right same⟩
  obtain ⟨g,hg,ph⟩ := cd_mul w hp.1 hh
  obtain ⟨H,other⟩ := bo_supply (F:=BUCoeff Q e o o B g) (count_one w)
  have out := (bo_layer w (bu_data w (bu_law w zero hB hg)) other).2
  obtain ⟨u,obs⟩ := (bo_sum_data w (bo_sum_data w out)).1 n hn nn
  refine ⟨u,(bmv_from w zero hB mask hp keep path ?_ ph other hn nn).mpr obs⟩
  intro l pl
  obtain ⟨_,m,k,s,z,_,_,pp,count,pz,kz,_⟩ := check.2
  have le := bo_prime w (bu_reading w zero hB mask).1 (bu_start am_refl am_refl) path hp pl pz
  obtain ⟨d,ke⟩ := (an_group w).reversible.toProbeSum.total k e
  exact ⟨k,s,d,⟨m,pp,count⟩,ke,defect_assoc w ke (an_swap w le) kz⟩

#print axioms BMvPair
#print axioms bmv_pair_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
