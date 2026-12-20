import CountPrimes

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d h j k m n p r s t u v x y z : X}
variable {T U : X → Prop}

/-- Test the newly reached row x. A hit adds one to the first reading
    and x to the second. A miss preserves both rows. -/
def ReadStep (Q : X → X → Prop) (e : X) (T : X → Prop) (x j u k v : X) : Prop :=
  (T x ∧ IntrinsicSum Q j e k ∧ IntrinsicSum Q u x v) ∨
  ((¬ T x) ∧ SameRow Q j k ∧ SameRow Q u v)

/-- Generate the endpoint and the two readings together by unit steps.
    The starting row is excluded from the tests. -/
def CountRead (Q : X → X → Prop) (e o : X) (T : X → Prop) (n c s : X) : Prop :=
  ∀ S : X → X → X → Prop,
    (∀ a j u, SameRow Q a o → SameRow Q j o → SameRow Q u o → S a j u) →
    (∀ a b j u k v, rc_count Q e o a → S a j u → IntrinsicSum Q a e b →
      ReadStep Q e T b j u k v → S b k v) → S n c s

theorem count_read_start (ao : SameRow Q a o) (jo : SameRow Q j o) (uo : SameRow Q u o) :
    CountRead Q e o T a j u := fun _ start _ => start a j u ao jo uo

theorem count_read_next (ha : rc_count Q e o a) (old : CountRead Q e o T a j u)
    (ab : IntrinsicSum Q a e b) (hit : ReadStep Q e T b j u k v) :
    CountRead Q e o T b k v :=
  fun S start step => step a b j u k v ha (old S start step) ab hit

theorem count_read_cases (read : CountRead Q e o T n c s) :
    (SameRow Q n o ∧ SameRow Q c o ∧ SameRow Q s o) ∨
    ∃ a j u, rc_count Q e o a ∧ CountRead Q e o T a j u ∧ IntrinsicSum Q a e n ∧
      ReadStep Q e T n j u c s := by
  refine (read (fun b k v => CountRead Q e o T b k v ∧
    ((SameRow Q b o ∧ SameRow Q k o ∧ SameRow Q v o) ∨
      ∃ a j u, rc_count Q e o a ∧ CountRead Q e o T a j u ∧ IntrinsicSum Q a e b ∧
        ReadStep Q e T b j u k v)) ?_ ?_).2
  · exact fun _ _ _ ao jo uo => ⟨count_read_start ao jo uo,.inl ⟨ao,jo,uo⟩⟩
  intro a b j u k v ha prev ab hit
  exact ⟨count_read_next ha prev.1 ab hit,.inr ⟨a,j,u,ha,prev.1,ab,hit⟩⟩

theorem count_read_counts (w : rw_marked Q e o f M D P) (read : CountRead Q e o T n c s) :
    rc_count Q e o n ∧ rc_count Q e o c ∧ rc_count Q e o s := by
  refine read (fun b k v => rc_count Q e o b ∧ rc_count Q e o k ∧ rc_count Q e o v)
    (fun _ _ _ ao jo uo => ⟨rc_null ao,rc_null jo,rc_null uo⟩) ?_
  rintro a b j u k v ha ⟨_,hj,hu⟩ ab (⟨_,jk,uv⟩|⟨_,jk,uv⟩)
  · exact ⟨rc_succ ha ab,rc_succ hj jk,count_add w hu (rc_succ ha ab) uv⟩
  exact ⟨rc_succ ha ab,count_move w hj jk,count_move w hu uv⟩

theorem count_read_exists (w : rw_marked Q e o f M D P)
    (test : ∀ x, rc_count Q e o x → T x ∨ ¬ T x)
    (hn : rc_count Q e o n) : ∃ c s, CountRead Q e o T n c s := by
  refine rc_induct hn (fun x => ∃ c s, CountRead Q e o T x c s)
    (fun _ ao => ⟨o,o,count_read_start ao am_refl am_refl⟩) ?_
  rintro a b ha ⟨j,u,old⟩ ab
  rcases test b (rc_succ ha ab) with hit|miss
  · have plus := (an_group w).reversible.toProbeSum.total
    obtain ⟨k,jk⟩ := plus j e
    obtain ⟨v,uv⟩ := plus u b
    exact ⟨k,v,count_read_next ha old ab (.inl ⟨hit,jk,uv⟩)⟩
  exact ⟨j,u,count_read_next ha old ab (.inr ⟨miss,am_refl,am_refl⟩)⟩

theorem read_step_unique (w : rw_marked Q e o f M D P) (xy : SameRow Q x y)
    (test : T x ↔ U y) (jr : SameRow Q j r) (us : SameRow Q u s)
    (left : ReadStep Q e T x j u k v) (right : ReadStep Q e U y r s c t) :
    SameRow Q k c ∧ SameRow Q v t := by
  have g := an_group w
  rcases left with ⟨tx,jk,uv⟩|⟨nx,jk,uv⟩
  · rcases right with ⟨_,rc,st⟩|⟨ny,_⟩
    · exact ⟨g.single ((ag_rows w jr am_refl am_refl).mp jk) rc,
        g.single ((ag_rows w us xy am_refl).mp uv) st⟩
    exact (ny (test.mp tx)).elim
  rcases right with ⟨uy,_⟩|⟨_,rc,st⟩
  · exact (nx (test.mpr uy)).elim
  exact ⟨am_trans (am_rev jk) (am_trans jr rc),am_trans (am_rev uv) (am_trans us st)⟩

/-- A different name for the endpoint, and even a different test with
    the same answers on count rows, yield the same two output rows. -/
theorem count_read_unique (w : rw_marked Q e o f M D P)
    (move : ∀ x y, rc_count Q e o x → rc_count Q e o y →
      SameRow Q x y → (T x ↔ U y))
    (left : CountRead Q e o T n c s) (right : CountRead Q e o U m k v)
    (nm : SameRow Q n m) : SameRow Q c k ∧ SameRow Q s v := by
  refine left (fun x j u => ∀ y r t, CountRead Q e o U y r t → SameRow Q x y →
    SameRow Q j r ∧ SameRow Q u t) ?_ ?_ m k v right nm
  · intro x j u xo jo uo y r t other xy
    rcases count_read_cases other with ⟨_,ro',to'⟩|⟨a,_,_,ha,_,ay,_⟩
    · exact ⟨am_trans jo (am_rev ro'),am_trans uo (am_rev to')⟩
    exact (roc_live w ha ay (am_trans (am_rev xy) xo)).elim
  intro a x j u b d ha ih ax hit y r t other xy
  rcases count_read_cases other with ⟨yo,_⟩|⟨z,l,h,hz,prev,zy,test⟩
  · exact (roc_live w ha ax (am_trans xy yo)).elim
  obtain ⟨jl,uh⟩ := ih z l h prev (rc_injective w ax zy xy)
  exact read_step_unique w xy (move x y (rc_succ ha ax) (rc_succ hz zy) xy) jl uh hit test

/-- The number and sum of positive divisor rows of n. -/
def DivisorRead (Q : X → X → Prop) (e o n c s : X) : Prop :=
  (¬ SameRow Q n o) ∧ CountRead Q e o (fun x => CountDvd Q e o x n) n c s

/-- A counting quotient of a nonzero target is positive. Its predecessor
    times d supplies the gap, so scanning through n omits no divisor. -/
theorem divisor_within (w : rw_marked Q e o f M D P) (hd : rc_count Q e o d)
    (nn : ¬ SameRow Q n o) (dn : CountDvd Q e o d n) : Within Q e o d n := by
  obtain ⟨k,hk,dk⟩ := dn
  obtain ⟨a,ha,ak⟩ := (rc_cases hk).resolve_left
    (fun ko => nn ((am_zero w dk).mpr (.inr ko)))
  obtain ⟨b,hb,da⟩ := cd_mul w hd ha
  exact ⟨b,hb,an_swap w (ag_distrib w ak da (am_one_right w (cd_axis w hd)) dk)⟩

theorem divisor_read_unique (w : rw_marked Q e o f M D P)
    (left : DivisorRead Q e o n c s) (right : DivisorRead Q e o m k v)
    (nm : SameRow Q n m) : SameRow Q c k ∧ SameRow Q s v :=
  count_read_unique w (T := fun x => CountDvd Q e o x n) (U := fun y => CountDvd Q e o y m)
    (fun _ _ _ _ xy =>
    ⟨fun dn => cd_move w dn xy nm,fun dm => cd_move w dm (am_rev xy) (am_rev nm)⟩)
    left.2 right.2 nm

theorem divisor_read_exists (w : rw_marked Q e o f M D P) (hn : rc_count Q e o n)
    (nn : ¬ SameRow Q n o) :
    ∃ c s, DivisorRead Q e o n c s ∧ rc_count Q e o c ∧ rc_count Q e o s ∧
      ∀ m k v, SameRow Q n m → DivisorRead Q e o m k v → SameRow Q c k ∧ SameRow Q s v := by
  obtain ⟨c,s,read⟩ := count_read_exists w (T := fun x => CountDvd Q e o x n)
    (fun _ hx => cd_decide w hx hn) hn
  have div : DivisorRead Q e o n c s := ⟨nn,read⟩
  exact ⟨c,s,div,(count_read_counts w read).2.1,(count_read_counts w read).2.2,
    fun _ _ _ nm other => divisor_read_unique w div other nm⟩

theorem read_smaller_back (w : rw_marked Q e o f M D P)
    (ab : IntrinsicSum Q a e b) (bp : Smaller Q e o b p) : Smaller Q e o a p := by
  obtain ⟨r,hr,_,br⟩ := bp
  obtain ⟨s,re⟩ := (an_group w).reversible.toProbeSum.total r e
  exact ⟨s,rc_succ hr re,roc_live w hr re,az_rotate w ab (an_swap w re) br⟩

theorem read_no_back (w : rw_marked Q e o f M D P)
    (ab : Smaller Q e o a b) (ba : Within Q e o b a) : False := by
  obtain ⟨u,hu,nu,au⟩ := ab
  obtain ⟨v,hv,bv⟩ := ba
  have g := an_group w
  obtain ⟨z,uv⟩ := g.reversible.toProbeSum.total u v
  have zo := g.cancel (az_rotate w au uv bv) (g.reversible.toProbeSum.zero (ra_origin w) a).2 am_refl
  exact nu (ro_proper w (roc_nonnegative w hu) (roc_nonnegative w hv)
    ((ag_rows w am_refl am_refl zo).mp uv)).1

/-- Before the final step at a prime, the unit is the only hit. -/
theorem divisor_prime_prefix (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (np : Smaller Q e o n p) :
    CountRead Q e o (fun x => CountDvd Q e o x p) n e e := by
  refine rc_induct hn (fun x => (¬ SameRow Q x o) → Smaller Q e o x p →
    CountRead Q e o (fun d => CountDvd Q e o d p) x e e) ?_ ?_ nn np
  · exact fun _ xo nx => (nx xo).elim
  intro a b ha ih ab _ bp
  have zero := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  rcases hs_row_cases w a o with ao|na
  · have be := am_rev ((rc_add_zero w ao).mp (an_swap w ab))
    have hit : CountDvd Q e o b p :=
      ⟨p,hp.1,am_move w am_one_left (am_rev be) am_refl am_refl⟩
    exact count_read_next ha (count_read_start (j := o) (u := o) ao am_refl am_refl) ab
      (.inl ⟨hit,zero,(ag_rows w am_refl (am_rev be) am_refl).mp zero⟩)
  have miss : ¬ CountDvd Q e o b p := by
    rintro ⟨k,hk,bk⟩
    have hb := rc_succ ha ab
    have ke := (hp.2.2.2 b k hb hk bk).resolve_left (fun be => na (rc_injective w ab zero be))
    have same := am_congr w (am_one_right w (cd_axis w hb)) bk am_refl (am_rev ke)
    exact read_no_back w bp ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev same)⟩
  exact count_read_next ha (ih na (read_smaller_back w ab bp)) ab (.inr ⟨miss,am_refl,am_refl⟩)

theorem divisor_prime (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (read : DivisorRead Q e o p c s) : IntrinsicSum Q e e c ∧ IntrinsicSum Q p e s := by
  obtain ⟨a,ha,ap⟩ := (rc_cases hp.1).resolve_left hp.2.1
  have na : ¬ SameRow Q a o := fun ao => hp.2.2.1 (am_rev ((rc_add_zero w ao).mp (an_swap w ap)))
  have old := divisor_prime_prefix w hp ha na ⟨e,count_one w,am_one_live w,ap⟩
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨b,two⟩ := plus e e
  obtain ⟨v,sum⟩ := plus e p
  have full : DivisorRead Q e o p b v :=
    ⟨hp.2.1,count_read_next ha old ap (.inl ⟨cd_self w hp.1,two,sum⟩)⟩
  obtain ⟨bc,vs⟩ := divisor_read_unique w full read am_refl
  exact ⟨(ag_rows w am_refl am_refl bc).mp two,(ag_rows w am_refl am_refl vs).mp (an_swap w sum)⟩

#print axioms ReadStep
#print axioms CountRead
#print axioms count_read_start
#print axioms count_read_next
#print axioms count_read_cases
#print axioms count_read_counts
#print axioms count_read_exists
#print axioms read_step_unique
#print axioms count_read_unique
#print axioms DivisorRead
#print axioms divisor_within
#print axioms divisor_read_unique
#print axioms divisor_read_exists
#print axioms read_smaller_back
#print axioms read_no_back
#print axioms divisor_prime_prefix
#print axioms divisor_prime
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
