import BWnSlope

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

/-- A small double total gives small changes on every fixed multiple
    of a root interval. This implication needs no new bound on the row. -/
theorem bwn_thin (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (thin : BOThin Q e o G) : BWnFlat Q e o G := by
  intro m C hm nm hC _
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨p,hp,np,price⟩ := bop_price w
  obtain ⟨k,hk,pm⟩ := cd_mul w hp hm
  obtain ⟨b,hb,late⟩ := thin k hk (aq_live w pm np nm)
  obtain ⟨a,ha,cc⟩ := cd_mul w hC hC
  obtain ⟨d,ba⟩ := plus b a
  refine ⟨d,count_add w hb ha ba,?_⟩
  intro n r l j t x y v u z hn nn dn root cr hj jl nj left right xv mv nz
  have bn := within_trans w ⟨a,ha,ba⟩ dn
  have fit := root.2.2 C a hC cc (within_trans w ⟨b,hb,an_swap w ba⟩ dn)
  obtain ⟨i,rr,in'⟩ := root.2.1
  have jn := within_trans w jl (within_trans w
    (be_mono w root.1 fit (aq_comm w cr (cd_axis w root.1)) rr) in')
  have ht := count_add w hn hj nj
  have nt : ¬ SameRow Q t o := fun to' => nn (ro_proper w (roc_nonnegative w hn)
    (roc_nonnegative w hj) ((ag_rows w am_refl am_refl to').mp nj)).1
  have tn : Within Q e o n t := ⟨j,hj,nj⟩
  obtain ⟨s,hs,tt⟩ := cd_mul w ht ht
  have hz := count_mul w hn hn nz
  obtain ⟨g,_,pz⟩ := cd_mul w hp hz
  obtain ⟨N,nN⟩ := plus n n
  obtain ⟨A,B,E,ss,AA,Bs,Eg⟩ := price n t s z g hn ht
    ⟨N,nN,bds_harmonic_add w (bo_inside w) jn nj nN⟩ tt nz pz
  obtain ⟨h,pu,_⟩ := am_total w (cd_axis w hp) u
  obtain ⟨X₁,kx,_⟩ := am_total w (cd_axis w hk) x
  obtain ⟨Y₁,ky,_⟩ := am_total w (cd_axis w hk) y
  obtain ⟨R,xR⟩ := grp.reversible.onto x o
  have inter := bo_sum_data w data
  have hv := whole_add w (bo_signed w inter right) (whole_neg w (bo_signed w inter left) xR)
    (ro_back w (an_swap w xv) xR)
  have old := be_extent w (be_both w hn ht tn nz tt) (late n x X₁ z hn nn bn left kx nz)
  have new := late t y Y₁ s ht nt (within_trans w bn tn) right ky tt
  have Ag := within_trans w ⟨A,count_add w hs hs ss,AA⟩ (within_trans w ⟨s,hs,Bs⟩ Eg)
  exact be_drop w hp np hz (whole_mul w (.inl hm) hv mv) pu pz
    (be_extent w Ag (bq_box_diff w new old
      (ag_distrib w (an_swap w xv) (am_compose w pm mv pu) kx ky) ss))

#print axioms bwn_thin
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
