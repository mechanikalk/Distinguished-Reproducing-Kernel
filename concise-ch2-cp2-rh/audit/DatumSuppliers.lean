import RHPositiveReturn
import RHDefectBound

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

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}


variable {ι : Type} {I : ι → Prop} {H : (ι → X → Prop) → X → Prop}
variable {N : ι → ι → X} {u₁ u₂ : ι → X}

/-- A raw restriction of either recovered table supplies the Hermitian
    entry law. Both index slots use the same point map. -/
theorem supplied_entries (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (p : ι → X)
    (raw : (∀ i j, I i → I j → K (p i) (p j) (N i j)) ∨
      ((∀ i, I i → rball Q e o (p i)) ∧ ∀ i j, I i → I j → L (p i) (p j) (N i j))) :
    HermitianEntries Q e o I N := by
  intro i j hi hj
  rcases raw with h|⟨ball,h⟩
  · exact (compact_cells w k' (h i i hi hi) (h j j hj hj) (h i j hi hj) (h j i hj hi)).2.2.1
  exact (partner_cells w l' (ball i hi) (ball j hj) (h i i hi hi) (h j j hj hj)
    (h i j hi hj) (h j i hj hi)).2.2.1

/-- The actual finite response has a self-adjoint diagonal. -/
theorem supplied_diagonal (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (sum : IndexSum Q o I H) (entries : HermitianEntries Q e o I N)
    (ru : ∀ i, I i → Aligned Q e (u₁ i)) (act : IndexAction Q e o I H N u₁ u₂)
    (read : IndexPair Q e o H u₂ u₁ t) : am_star Q e o t t := by
  have other := (hermitian_action w pin sum entries ru ru act act).mp read
  obtain ⟨s,_,ts,_⟩ := am_star_total w (index_pair_axis w sum read)
  have flipped : IndexPair Q e o H u₁ u₂ s := by
    unfold IndexPair at read ⊢
    refine index_star w pin sum read ts ?_ ?_
    · rintro i a _ ⟨_,up,m⟩
      exact am_closed w m (am_star_axis w (am_star_rev w up))
    rintro i a b hi ⟨v,uv,m⟩ ab
    obtain ⟨d,_,ud,_⟩ := am_star_total w (index_action_axis w sum entries act i hi)
    exact ⟨d,ud,aq_comm w (mul_star w m ud (am_star_rev w uv) ab) (ru i hi)⟩
  exact am_star_move w ts am_refl (index_pair_single w sum flipped other)

/-- A single scalar comparison is enough for a nonreal parameter.
    Reality of the comparison and positivity of the norm are outputs. -/
theorem supplied_response (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (sum : IndexSum Q o I H) (entries : HermitianEntries Q e o I N)
    (ru : ∀ i, I i → Aligned Q e (u₁ i)) (nz : ∃ i, I i ∧ ¬ SameRow Q (u₁ i) o)
    (act : IndexAction Q e o I H N u₁ u₂) :
    ∃ d t, IndexPair Q e o H u₁ u₁ d ∧ ro_positive Q e o d ∧
      IndexPair Q e o H u₂ u₁ t ∧ am_star Q e o t t ∧
      ∀ s c, Casimir Q e o s c → ¬ am_star Q e o s s →
        (am_mul Q e o c d t ∨ (∃ b, IntrinsicSum Q c b o ∧ am_mul Q e o b d t) ∨
          (∀ i, I i → am_mul Q e o c (u₁ i) (u₂ i))) →
          Critical Q e o s := by
  obtain ⟨d,diag⟩ := index_pair_total w sum ru ru
  obtain ⟨t,read⟩ := index_pair_total w sum (index_action_axis w sum entries act) ru
  have pd := index_pair_pos w sum diag nz
  have tt := supplied_diagonal w pin sum entries ru act read
  refine ⟨d,t,diag,pd,read,tt,?_⟩
  intro s c cs non matching
  refine ((casimir_real w pin cs).mp ?_).resolve_left non
  have real : ∀ a, am_mul Q e o a d t → am_star Q e o a a := by
    intro a ct
    obtain ⟨r,_,cr,_⟩ := am_star_total w (ad_axis w ct)
    have rd := ro_self w pd.1
    have rt := mul_star w ct cr rd tt
    have dr := am_star_axis w rd
    have eq := (am_cancel w pd.2 (aq_comm w rt dr) (aq_comm w ct dr)).mpr am_refl
    exact am_star_move w cr am_refl eq
  rcases matching with ct|⟨b,cb,bt⟩|eig
  · exact real _ ct
  · exact ro_difference w (real _ bt) am_star_zero (an_swap w cb)
  exact hermitian_eigen w pin sum entries ru nz act eig

/-- The split test only uses multiplication, conjugation and cancellation. -/
theorem supplied_norm (w : rw_marked Q e o f M D P)
    (nn : ¬ SameRow Q n o) (uv : am_mul Q e o u v n) :
    NormAt Q e o u n ↔ am_star Q e o u v := by
  have nu := fun z => nn ((am_zero w uv).mpr (.inl z))
  refine ⟨?_,fun star => ⟨v,star,uv⟩⟩
  rintro ⟨r,ur,prod⟩
  exact am_star_move w ur am_refl ((am_cancel w nu prod uv).mpr am_refl)

/-- The motion between a point and its mirror is already supplied.
    Test the same action at the original point to distinguish a fixed row. -/
theorem supplied_motion (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ra : Aligned Q e a) (na : ¬ SameRow Q a o)
    (pair : DefectPairPoint Q e o f a b c x y) :
    (∃ T, TableAction K T ∧ TableAction L T ∧ T x y) ∧
    (∀ r, K x x r ↔ K y y r) ∧ (∀ r, L x x r ↔ L y y r) ∧
    (WeakLabel Q e o f K a b c ↔ SameRow Q x y) ∧
    ∀ T, TableAction K T → T x y → (T x x ↔ WeakLabel Q e o f K a b c) := by
  obtain ⟨mir,eq⟩ := pair_compact_iff w pin k' ra na pair
  obtain ⟨i,di,_⟩ := (compact_entries w k').2.2 x
  obtain ⟨m,xx,mi⟩ := (hs_compact w).mp ((k' _ _ _).mp di)
  have dj := (k' y y i).mpr ((hs_compact w).mpr ⟨m,(hs_mirror_law w true mir mir m).mp xx,mi⟩)
  obtain ⟨_,val,_⟩ := ap_total w x x
  obtain ⟨same,move,keep⟩ := shell_orbit (y:=y) w k' l' val
  have action := move.mp (same.mp (.inl ⟨i,di,dj⟩))
  have test : WeakLabel Q e o f K a b c ↔ SameRow Q x y := by
    refine (weak_label_iff w pin k').trans (eq.symm.trans ?_)
    obtain ⟨q,t,read⟩ := hs_affine_compact w x y
    refine (label_unit w pin k' mir read).trans ?_
    constructor
    · intro qo
      have col := (exact_column_iff w pin read).mp qo
      obtain ⟨l,_,lx⟩ := (polar_row_iff w am_unit am_unit).mp col
      exact am_rev ((affine_multiple w).mp ⟨l,lx⟩)
    intro xy
    exact (label_unit w pin k' mir read).mp
      ⟨i,di,(k' _ _ _).mpr ((hs_compact w).mpr
        ⟨m,hs_move w xx am_refl am_refl am_refl xy,mi⟩)⟩
  refine ⟨action,(keep action).1,(keep action).2,test,?_⟩
  intro T act xy
  refine Iff.trans ?_ test.symm
  exact ⟨fun fixed => (hs_action_linear w k' l' act).2.1 fixed xy,
    fun same => act.respects am_refl ((hs_point_rows w k' l' y x).2.mp (am_rev same)) xy⟩

/-- Even after fixing a nonreal parameter and its exact Casimir,
    every finite prefix may exist without giving a boundary zero. -/
theorem supplied_prefix (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e) :
    ∃ s c z, Aligned Q e s ∧ ¬ am_star Q e o s s ∧ Casimir Q e o s c ∧ IntrinsicSum Q c e z ∧
      (∀ d n, rc_count Q e o d → IntrinsicSum Q d e n → ∃ r h, Prefix Q e o z n r h) ∧
      (∀ n, ¬ Boundary Q e o n s) ∧ ¬ am_star Q e o c c := by
  obtain ⟨s,rs,nr,off⟩ := (line_examples w).2.1
  obtain ⟨c,rc,one⟩ := casimir_total w pin rs
  have cs := (one c).mpr rfl
  obtain ⟨z,cz⟩ := (an_group w).reversible.toProbeSum.total c e
  exact ⟨s,c,z,rs,nr,cs,cz,fun _ n count => prefix_total w pin (an_sum_axis w rc am_unit cz) count n,
    fun _ nz => off (boundary_line w pin nz).2.2,
    fun h => off (((casimir_real w pin cs).mp h).resolve_left nr)⟩

/-- A scalar deletion already commutes with every table symmetry.
    Only the first clause of hs_central has to be tested. -/
theorem supplied_deletion (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (np : ¬ SameRow Q p o) (pn : NormAt Q e o p n)
    (ra : Aligned Q e a) (live : ¬ SameRow Q a o) (rb : Aligned Q e b)
    (bd : IntrinsicSum Q b d a) (ud : am_mul Q e o u d a) (uv : am_mul Q e o u v n) :
    let R := DeletionAction Q e o p a b
    (∀ T, TableAction K T → ∀ {x y j k}, T x j → T y k → (R x y ↔ R j k)) ∧
    (TableAction K R ↔ TableAction L R) ∧
    (TableAction K R ↔ am_star Q e o u v) ∧
    (TableAction K R ↔ NormAt Q e o u n) := by
  let R := DeletionAction Q e o p a b
  obtain ⟨_,sp,_⟩ := id pn
  obtain ⟨_,_,_,_,_,_,_,graph,_⟩ := deletion_total w pin (am_star_axis w sp) ra rb live
  have commute : ∀ T, TableAction K T → ∀ {x y j k}, T x j → T y k → (R x y ↔ R j k) := by
    intro T act x y j k xj yk
    have jx : Reverse T j x := xj
    have ky : Reverse T k y := yk
    exact (graph x y).trans (Iff.trans
      ⟨(hs_action_linear w k' l' act).2.2.2 xj yk,
        (hs_action_linear w k' l' (hs_action_reverse act)).2.2.2 jx ky⟩ (graph j k).symm)
  have sol := rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,M,D,P,w,k',l'⟩)
  have center : TableAction K R ↔ hs_central K R := ⟨fun h => ⟨h,commute⟩,fun h => h.1⟩
  have star := center.trans (deletion_conjugate w k' l' np pn ra live rb bd ud uv)
  have nn := fun h => np ((norm_zero w pn).mp h)
  exact ⟨commute,(hs_same_group sol _).2,star,star.trans (supplied_norm w nn uv).symm⟩

/-- A single recovered table supplies the operator, motion and deletion
    tests together. No new predicate identifies a formal response with
    a vector in a finite action. -/
theorem suppliers_from_datum (h : Concise.ContactInput.datum Q) :
    ∃ e o f i K L, Origin Q o ∧ Turn Q e o i ∧ hs_shared Q e K L ∧
    PositiveReturn Q e o f i K L ∧ DefectBound Q e o f K ∧
    (∀ (ι : Type) (I : ι → Prop) (p : ι → X) (N : ι → ι → X),
      ((∀ j k, I j → I k → K (p j) (p k) (N j k)) ∨
        ((∀ j, I j → rball Q e o (p j)) ∧ ∀ j k, I j → I k → L (p j) (p k) (N j k))) →
      HermitianEntries Q e o I N ∧
      ∀ H u v, IndexSum Q o I H → (∀ j, I j → Aligned Q e (u j)) →
        (∃ j, I j ∧ ¬ SameRow Q (u j) o) → IndexAction Q e o I H N u v →
        ∃ d t, IndexPair Q e o H u u d ∧ ro_positive Q e o d ∧
          IndexPair Q e o H v u t ∧ am_star Q e o t t ∧
          ∀ s c, Casimir Q e o s c → ¬ am_star Q e o s s →
            (am_mul Q e o c d t ∨ (∃ b, IntrinsicSum Q c b o ∧ am_mul Q e o b d t) ∨
          (∀ j, I j → am_mul Q e o c (u j) (v j))) → Critical Q e o s) ∧
    (∀ p n a b d u v, ¬ SameRow Q p o → NormAt Q e o p n →
      Aligned Q e a → ¬ SameRow Q a o → Aligned Q e b →
      IntrinsicSum Q b d a → am_mul Q e o u d a → am_mul Q e o u v n →
      let R := DeletionAction Q e o p a b
      (∀ T, TableAction K T → ∀ {x y j k}, T x j → T y k → (R x y ↔ R j k)) ∧
      (TableAction K R ↔ TableAction L R) ∧
      (TableAction K R ↔ am_star Q e o u v) ∧
      (TableAction K R ↔ NormAt Q e o u n)) ∧
    (∀ a b c, Aligned Q e a → ¬ SameRow Q a o → Aligned Q e b → Aligned Q e c →
      ∃ x y, DefectPairPoint Q e o f a b c x y ∧
        (∃ T, TableAction K T ∧ TableAction L T ∧ T x y) ∧
        (∀ r, K x x r ↔ K y y r) ∧ (∀ r, L x x r ↔ L y y r) ∧
        (WeakLabel Q e o f K a b c ↔ SameRow Q x y) ∧
        ∀ T, TableAction K T → T x y → (T x x ↔ WeakLabel Q e o f K a b c)) ∧
    WeakLabel Q e o f K e e e ∧ ¬ WeakLabel Q e o f K e e i ∧
    ∃ s c z, Aligned Q e s ∧ ¬ am_star Q e o s s ∧ Casimir Q e o s c ∧ IntrinsicSum Q c e z ∧
      (∀ d n, rc_count Q e o d → IntrinsicSum Q d e n → ∃ r h, Prefix Q e o z n r h) ∧
      (∀ n, ¬ Boundary Q e o n s) ∧ ¬ am_star Q e o c c := by
  obtain ⟨e,K,L,sol,pin⟩ := hs_exact_criterion.mp h
  obtain ⟨o,f,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  obtain ⟨one,i,hi,fail⟩ := bound_examples w pin k' l'
  refine ⟨e,o,f,i,K,L,ra_origin w,hi,hs_at_pair sol pin,positive_return w pin k' l' hi,
    defect_bound w pin k' l' hi,?_,fun _ _ _ _ _ _ _ => supplied_deletion w pin k' l',?_,
    one,fail,supplied_prefix w pin⟩
  · intro ι I p N raw
    have entries := supplied_entries w k' l' p raw
    exact ⟨entries,fun _ _ _ sum => supplied_response w pin sum entries⟩
  intro a b c ra na rb rc
  obtain ⟨x,y,pair⟩ := defect_pair_point w ra na rb rc
  exact ⟨x,y,pair,supplied_motion w pin k' l' ra na pair⟩

#print axioms supplied_entries
#print axioms supplied_diagonal
#print axioms supplied_response
#print axioms supplied_norm
#print axioms supplied_motion
#print axioms supplied_prefix
#print axioms supplied_deletion
#print axioms suppliers_from_datum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
