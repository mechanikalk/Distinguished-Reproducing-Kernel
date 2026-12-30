import BNpHit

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

/-- Sum the exact signed identities in the original order, keeping
    the comparison with the divisor scan at each intermediate endpoint. -/
theorem bnp_scan (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (one : F e e) (fac : BBFactors Q e o F)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hl : rc_count Q e o l)
    (scan : BOScan Q e o (BSpSlice Q e o (BSpRough Q e o t F) l) o n s) :
    ∃ u v p b c,
      BOScan Q e o (BNpPart Q e o (BSpRough Q e o t F) l) o n u ∧
      BOScan Q e o (BDsPass Q e o (BNpPart Q e o (BSpRough Q e o t F) l)
        (BNpPart Q e o (BNpFlip Q o (BNpOnly Q e o (BSpRough Q e o t F))) l)) o n v ∧
      am_mul Q e o l u p ∧ am_mul Q e o l s b ∧ IntrinsicSum Q b c p ∧ Within Q e o c v := by
  let R := BSpRough Q e o t F
  let I := BNpPart Q e o R l
  let J := BNpPart Q e o (BNpFlip Q o (BNpOnly Q e o R)) l
  have src := bsp_rough_data w data ht nt
  have pos := bnp_part w src hl
  have mix := bds_data w pos (bnp_part w (bnp_flip w (bnp_only w src)) hl)
  have plus := (an_group w).reversible.toProbeSum.total
  have rl := cd_axis w hl
  refine scan (fun n s => ∃ u v p b c,
      BOScan Q e o I o n u ∧ BOScan Q e o (BDsPass Q e o I J) o n v ∧
      am_mul Q e o l u p ∧ am_mul Q e o l s b ∧ IntrinsicSum Q b c p ∧ Within Q e o c v) ?_ ?_
  · intro n s no' so
    exact ⟨o,o,o,o,o,bo_start no' am_refl,bo_start no' am_refl,am_zero_right w rl,
      am_move w (am_zero_right w rl) am_refl (am_rev so) am_refl,
      (rc_add_zero w am_refl).mpr am_refl,bo_inside w⟩
  rintro i d a s hi ⟨u,v,p,b,c,left,right,lu,la,bc,cv⟩ id' step
  have hd := rc_succ hi id'
  have nd := roc_live w hi id'
  obtain ⟨dvd,x,slice,ax⟩ := step.resolve_right (fun miss => miss.1 (cd_zero w hd am_refl))
  obtain ⟨y,part⟩ := pos.1 _ hd nd
  obtain ⟨z,pass⟩ := mix.1 _ hd nd
  obtain ⟨r,lx,_⟩ := am_total w rl x
  obtain ⟨k,ly,_⟩ := am_total w rl y
  obtain ⟨m,mz,rm⟩ := bnp_hit w data one fac ht nt hl hd nd slice part pass lx ly
  obtain ⟨U,uy⟩ := plus u y
  obtain ⟨V,vz⟩ := plus v z
  obtain ⟨N,cm⟩ := plus c m
  obtain ⟨A,lU,_⟩ := am_total w rl U
  obtain ⟨B,ls,_⟩ := am_total w rl s
  exact ⟨U,V,A,B,N,bo_next hi left id' (.inl ⟨dvd,y,part,uy⟩),
    bo_next hi right id' (.inl ⟨dvd,z,pass,vz⟩),lU,ls,
    bp_grid w bc rm (ag_distrib w uy lu ly lU) (ag_distrib w ax la lx ls) cm,
    bds_harmonic_add w cv mz cm vz⟩

#print axioms bnp_scan
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
