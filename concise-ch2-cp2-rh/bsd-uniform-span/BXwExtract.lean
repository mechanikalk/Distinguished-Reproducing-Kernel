import BCeCommon
import BCuLift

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

/-- Read every marked hit back from the scan. Entries may have
    different clearings. Keep the exact coordinate rows of all hits. -/
theorem bxw_extract (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (ar : Box Q e o A r) (br : Box Q e o B r)
    (hp : CountPrime Q e o p) (wide : BCeWide Q e o r p)
    (bounded : ∀ x y, F x y → BCeIn Q e o r x y)
    (tally : BCeTally Q e o A B p F a) :
    ∃ U, BCuList Q e o A B a U ∧
      (∀ x y, U x y → ∃ u v, F u v ∧ SameRow Q x u ∧ SameRow Q y v) ∧
      ∀ x y, F x y → BUPoint Q e o A B x y → U x y := by
  obtain ⟨m,_,pp,read⟩ := tally
  let captured := fun j b => ∃ U, BCuList Q e o A B b U ∧
    (∀ x y, U x y → ∃ u v i, F u v ∧ SameRow Q x u ∧ SameRow Q y v ∧
      BVCell Q e o p x y i ∧ Within Q e o i j) ∧
    ∀ x y i, F x y → BUPoint Q e o A B x y → BVCell Q e o p x y i →
      rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i j → U x y
  have full : captured m a := by
    refine read (fun j b _ => captured j b) ?_ ?_
    · intro j b _ jo bo _
      refine ⟨_,bcu_empty bo,fun _ _ bad => bad.elim,?_⟩
      rintro _ _ i _ _ _ hi ni ⟨d,hd,id'⟩
      exact (ni (ro_proper w (roc_nonnegative w hi) (roc_nonnegative w hd)
        ((ag_rows w am_refl am_refl jo).mp id')).1).elim
    rintro j k b _ c _ _ ⟨U,list,old,all⟩ jk step
    have le : Within Q e o j k := ⟨e,count_one w,jk⟩
    rcases step with ⟨⟨hit,u,v,uv,cell⟩,bc,_⟩|⟨miss,bc,_⟩
    · have pt := (bce_hit w hr ar br hp wide (bounded u v uv) cell).mp hit
      have fresh : BCuFresh Q U u v := by
        intro x y xy ux vy
        obtain ⟨_,_,i,_,_,_,other,t,ht,it⟩ := old x y xy
        have ki := bv_cell_same w hp pp (bv_cell_move w cell ux vy am_refl) other
        have eq := count_bound_antisymm w le ⟨t,ht,(ag_rows w ki am_refl am_refl).mpr it⟩
        have grp := an_group w
        exact roc_live w (rc_null am_refl) (grp.reversible.toProbeSum.zero (ra_origin w) e).1
          (grp.cancel jk (grp.reversible.toProbeSum.zero (ra_origin w) j).2 (am_rev eq))
      refine ⟨_,bcu_insert list bc pt fresh,?_,?_⟩
      · rintro x y (xy|⟨xu,yv⟩)
        · obtain ⟨l,t,i,lt,xl,yt,here,ij⟩ := old x y xy
          exact ⟨l,t,i,lt,xl,yt,here,within_trans w ij le⟩
        exact ⟨u,v,k,uv,xu,yv,bv_cell_move w cell (am_rev xu) (am_rev yv) am_refl,bo_inside w⟩
      intro x y i xy point here hi ni ik
      rcases hs_row_cases w i k with eq|ne
      · exact .inr (bce_same w hp hr wide (bounded x y xy) (bounded u v uv)
          (bv_cell_move w here am_refl am_refl eq) cell)
      exact .inl (all x y i xy point here hi ni (bqh_back w jk ik ne))
    refine ⟨U,bcu_index w list bc,?_,?_⟩
    · intro x y xy
      obtain ⟨l,t,i,lt,xl,yt,here,ij⟩ := old x y xy
      exact ⟨l,t,i,lt,xl,yt,here,within_trans w ij le⟩
    intro x y i xy point here hi ni ik
    refine all x y i xy point here hi ni (bqh_back w jk ik ?_)
    intro eq
    have cell := bv_cell_move w here am_refl am_refl eq
    exact miss ⟨(bce_hit w hr ar br hp wide (bounded x y xy) cell).mpr point,x,y,xy,cell⟩
  obtain ⟨U,list,old,all⟩ := full
  refine ⟨U,list,?_,?_⟩
  · intro x y xy
    obtain ⟨u,v,_,uv,xu,yv,_⟩ := old x y xy
    exact ⟨u,v,uv,xu,yv⟩
  intro x y xy point
  obtain ⟨i,hi,ni,im,cell⟩ := bce_seen w hp wide pp (bounded x y xy)
  exact all x y i xy point cell hi ni im

#print axioms bxw_extract
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
