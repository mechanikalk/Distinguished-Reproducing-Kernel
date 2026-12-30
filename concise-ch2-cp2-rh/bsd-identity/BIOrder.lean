import BIMeasure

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


variable {C : X → X → X → X → X → X → X → X → X → X → Prop}

/-- Allow an arbitrary target on the original second slot. The
    requirement is that the returned slot plus that target is blank. -/
def BITarget (Q : X → X → Prop) (e o : X)
    (C : X → X → X → X → X → X → X → X → X → X → Prop) (z r : X) : Prop :=
  ∃ u h v g U H V G k, C z z u h v g U H V G ∧
    Combination Q e o g v g h k ∧ IntrinsicSum Q k r o

theorem bi_target (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (seq : HVSequence Q e o i q C) (qn : NormAt Q e o q n)
    (base : HVAt Q C z z o t) : BITarget Q e o C z r ↔ SameRow Q r n := by
  have force : ∀ {u h v g U H V G k}, C z z u h v g U H V G →
      Combination Q e o g v g h k → IntrinsicSum Q k n o := by
    intro u h v g U H V G k path col
    obtain ⟨_,_,_,_,_,_,_,_,old,zero,_⟩ := id base
    obtain ⟨uu,_,_,gg,_⟩ := hv_single w seq old path
    have gu := an_swap w ((ag_rows w uu gg am_refl).mp zero)
    obtain ⟨_,_,_,rh,_,rg,_,_,_,_,_,_,qm,_,area,_⟩ := hv_area w hi (hv_diagonal seq path)
    obtain ⟨_,_,gh,vh,add⟩ := bi_reverse w rh rg (bi_area_row w area (norm_unique w qm qn))
    obtain ⟨_,_,sq,cross,step⟩ := col
    have plus := (ag_rows w (am_congr w vh (aq_comm w cross rh) am_refl am_refl) am_refl am_refl).mp add
    exact defect_assoc w step plus (ag_distrib w gu sq gh (am_zero_right w rg))
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,_,path,col,add⟩
    exact an_unique w add (force path col)
  intro rn
  obtain ⟨u,h,v,g,U,H,V,G,path,_⟩ := base
  obtain ⟨_,_,_,_,rv,rg,_⟩ := hv_area w hi (hv_diagonal seq path)
  obtain ⟨k,col⟩ := combine_total w rg rv g h
  exact ⟨u,h,v,g,U,H,V,G,k,path,col,(ag_rows w am_refl rn am_refl).mpr (force path col)⟩

/-- A second shift with the same row gives the diagonal change,
    without equating names. -/
theorem bi_coincident (w : rw_marked Q e o f M D P)
    (seq : HVSequence Q e o i q C) (same : SameRow Q s z)
    (val : HVAt Q C z s c t) : HVAt Q C z z c t := by
  obtain ⟨u,h,v,g,U,H,V,G,path,add,change⟩ := val
  refine ⟨u,h,v,g,U,H,V,G,?_,add,change⟩
  have move : ∀ {n a b x y}, NormStep Q e o s n a b x y → NormStep Q e o z n a b x y := by
    rintro _ _ _ _ _ ⟨_,_,sa,plus,na,last⟩
    exact ⟨_,_,am_move w sa same am_refl am_refl,plus,na,last⟩
  refine seq (fun _ T => ∀ {u h v g U H V G}, T z s u h v g U H V G →
    T z z u h v g U H V G) ?_ ?_ path
  · exact fun {_ _ _ _ _ _ _ _} id' => id'
  rintro _ _ _ _ _ prev _ _ _ _ _ _ _ _ _ _ _
    ⟨_,_,_,_,_,_,_,_,base,⟨a,m,hu,b⟩,d,k,gv,l⟩
  exact ⟨_,_,_,_,_,_,_,_,prev base,⟨a,m,hu,move b⟩,d,k,gv,move l⟩

/-- Exact division by the squared gap, with the same reading at
    coincidence. The factor is obtained before multiplying by the gap. -/
def BIChange (Q : X → X → Prop) (e o n : X)
    (C : X → X → X → X → X → X → X → X → X → X → Prop) (z : X) : Prop :=
  ∀ d s x, Aligned Q e d → IntrinsicSum Q z d s → am_mul Q e o d d x →
    ∃ c t a r m, HVAt Q C z s c t ∧ am_mul Q e o t t a ∧ am_mul Q e o a n r ∧
      BIArea Q e o C s m ∧ am_mul Q e o x r m ∧ (SameRow Q s z → BISecond Q e o C z r)

theorem bi_change (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (seq : HVSequence Q e o i q C) (rz : Aligned Q e z)
    (qn : NormAt Q e o q n) (nn : ¬ SameRow Q n o)
    (base : HVAt Q C z z o l) : BIChange Q e o n C z := by
  intro d s x rd zd dd
  have rs := an_sum_axis w rz rd zd
  obtain ⟨c,t,mix⟩ := hv_values w seq rz rs
  obtain ⟨b,k,atS⟩ := hv_values w seq rs rs
  obtain ⟨y,m,_,_,bb,yn,_,_,area,_⟩ := bi_measure w hi seq rs qn nn atS
  have rt := (bi_axes w seq mix).2
  obtain ⟨a,tt,_⟩ := am_total w rt t
  obtain ⟨r,an',_⟩ := am_total w (am_closed w tt rt) n
  refine ⟨c,t,a,r,m,mix,tt,an',(area m).mpr am_refl,bi_gap w seq rd zd base mix atS tt an' bb yn dd,?_⟩
  intro eq
  have diag := bi_coincident w seq eq mix
  obtain ⟨_,_,_,_,_,_,tt',bn,_,second⟩ := bi_measure w hi seq rz qn nn diag
  exact (second r).mpr ⟨((hv_unique w seq base).mp diag).1,
    am_congr w an' bn (am_congr w tt tt' am_refl am_refl) am_refl⟩

/-- Both the zero and the nonzero alternatives hold for the actual
    area. The second reading is obtained without a choice of sign. -/
def BILaw (Q : X → X → Prop) (e o q : X)
    (C : X → X → X → X → X → X → X → X → X → X → Prop) : Prop :=
  ∀ z, Aligned Q e z →
    (BSDOrderOne Q o C z ↔ BIOrderTwo Q e o C z) ∧
    (∃ m, BIArea Q e o C z m ∧ ∀ r, BIArea Q e o C z r ↔ SameRow Q r m) ∧
    ∀ c t, HVAt Q C z z c t →
      ∃ n a m, NormAt Q e o q n ∧ ¬ SameRow Q n o ∧
        am_mul Q e o c c a ∧ am_mul Q e o a n m ∧ BIArea Q e o C z m ∧
        (SameRow Q m o ↔ SameRow Q c o) ∧
        (SameRow Q c o → (∀ r, BITarget Q e o C z r ↔ SameRow Q r n) ∧ BIChange Q e o n C z ∧
          ∃ b l, am_mul Q e o t t b ∧ am_mul Q e o b n l ∧ ¬ SameRow Q l o ∧
            ∀ r, BISecond Q e o C z r ↔ SameRow Q r l)

theorem bi_law (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (seq : HVSequence Q e o i q C) : BILaw Q e o q C := by
  intro z rz
  obtain ⟨_,_,_,_,_,_,_,_,path⟩ := hv_total w seq rz rz
  obtain ⟨_,_,_,_,_,_,_,_,_,_,n,_,qn,pn,_⟩ := hv_area w hi (hv_diagonal seq path)
  have nn := pn.2
  obtain ⟨c,t,val⟩ := hv_values w seq rz rz
  obtain ⟨_,m,_,_,_,_,_,_,area,second⟩ := bi_measure w hi seq rz qn nn val
  refine ⟨⟨?_,?_⟩,⟨m,(area m).mpr am_refl,area⟩,?_⟩
  · rintro ⟨u,root,nu⟩
    obtain ⟨_,_,_,l,_,_,uu,bn,_,law⟩ := bi_measure w hi seq rz qn nn root
    exact ⟨l,(law l).mpr ⟨am_refl,am_refl⟩,aq_live w bn (aq_live w uu nu nu) nn⟩
  · rintro ⟨l,lead,_⟩
    have co := ((second l).mp lead).1
    have root := (hv_unique (c':=o) (t':=t) w seq val).mpr ⟨am_rev co,am_refl⟩
    exact ⟨t,root,(hv_live w hi kc lc rz (hv_at seq root)).2⟩
  intro u v reading
  obtain ⟨a,y,b,l,uu,an',vv,bn,actual,change⟩ := bi_measure w hi seq rz qn nn reading
  refine ⟨n,a,y,qn,nn,uu,an',(actual y).mpr am_refl,⟨?_,?_⟩,?_⟩
  · exact fun yo => (ro_cases w u).resolve_right (fun nu => aq_live w an' (aq_live w uu nu nu) nn yo)
  · exact fun uo => (am_zero w an').mpr (.inl ((am_zero w uu).mpr (.inl uo)))
  intro uo
  have root := (hv_unique (c':=o) (t':=v) w seq reading).mpr ⟨am_rev uo,am_refl⟩
  have nv := (hv_live w hi kc lc rz (hv_at seq root)).2
  exact ⟨fun _ => bi_target w hi seq qn root,bi_change w hi seq rz qn nn root,b,l,vv,bn,aq_live w bn (aq_live w vv nv nv) nn,
    fun r => ⟨fun h => ((change r).mp h).2,fun rl => (change r).mpr ⟨uo,rl⟩⟩⟩

#print axioms BITarget
#print axioms bi_target
#print axioms bi_coincident
#print axioms BIChange
#print axioms bi_change
#print axioms BILaw
#print axioms bi_law
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
