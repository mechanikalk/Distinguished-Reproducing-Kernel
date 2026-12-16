import NativeFrameLaws

/-! Fix the axis and the imaginary mark while changing the second mark.
The same code, term, point, stream and limit witnesses apply on both sides.
No pairing agreement or completion hypothesis is used for transport. -/
set_option genInjectivity false
set_option maxHeartbeats 3200000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.ScalarAgreement
variable {X : Type} {Q : X → X → Prop} {e f g : X}
variable (a : ScalarAgreement Q e f g)
include a

theorem integer (t : IntegerTerm) (x : X) :
    IntegerTerm.Draw Q e f t x ↔ IntegerTerm.Draw Q e g t x := by
  induction t generalizing x with
  | one => exact Iff.rfl
  | nat n => exact a.numeral n x
  | lit j =>
    cases j with
    | ofNat n => exact a.numeral n x
    | negSucc n =>
      exact exists_congr fun u => and_congr (a.numeral n.succ u) (a.opposite u x)
  | neg _ ih => exact exists_congr fun u => and_congr (ih u) (a.opposite u x)
  | add _ _ l r =>
    exact exists_congr fun u => and_congr (l u)
      (exists_congr fun v => and_congr (r v) (a.plus u v x))
  | sub _ _ l r =>
    exact exists_congr fun u => and_congr (l u)
      (exists_congr fun v => and_congr (r v) (a.difference u v x))
  | mul _ _ l r =>
    exact exists_congr fun u => and_congr (l u)
      (exists_congr fun v => and_congr (r v) (a.times u v x))

theorem gaussian (i : X) (t : GaussianTerm) (x : X) :
    t.Draw Q e f i x ↔ t.Draw Q e g i x := by
  induction t generalizing x with
  | zero | one | imag => exact Iff.rfl
  | neg _ ih => exact exists_congr fun u => and_congr (ih u) (a.opposite u x)
  | inv _ ih => exact exists_congr fun u => and_congr (ih u) (a.inverse u x)
  | add _ _ l r =>
    exact exists_congr fun u => and_congr (l u)
      (exists_congr fun v => and_congr (r v) (a.plus u v x))
  | mul _ _ l r =>
    exact exists_congr fun u => and_congr (l u)
      (exists_congr fun v => and_congr (r v) (a.times u v x))

theorem lt (x y : X) : PointLT Q e f x y ↔ PointLT Q e g x y :=
  exists_congr fun n => exists_congr fun z => and_congr (a.numeral n.succ z) (a.plus x z y)

theorem nat_le (n m : Nat) : PointNatLE Q e f n m ↔ PointNatLE Q e g n m :=
  exists_congr fun x => and_congr (a.numeral n x)
    (exists_congr fun y => and_congr (a.numeral m y) (or_congr Iff.rfl (a.lt x y)))

theorem int_equal (u v : IntegerTerm) :
    IntegerTerm.Equal Q e f u v ↔ IntegerTerm.Equal Q e g u v :=
  exists_congr fun x => and_congr (a.integer u x) (a.integer v x)

theorem int_less (u v : IntegerTerm) :
    IntegerTerm.Less Q e f u v ↔ IntegerTerm.Less Q e g u v :=
  exists_congr fun x => and_congr (a.integer u x)
    (exists_congr fun y => and_congr (a.integer v y) (a.lt x y))

theorem code_test (z : GaussianCode) (l r d : IntegerTerm) :
    PointCode.Test Q e f z l r d ↔ PointCode.Test Q e g z l r d :=
  and_congr (a.int_equal _ _) (a.int_equal _ _)

theorem eval (t : GaussianTerm) (z : GaussianCode) :
    PointEval Q e f t z ↔ PointEval Q e g t z := by
  induction t generalizing z with
  | zero | one | imag => exact a.code_test z _ _ _
  | neg _ ih => exact exists_congr fun u => and_congr (ih u) (a.code_test z _ _ _)
  | add _ _ l r | mul _ _ l r =>
    exact exists_congr fun u => exists_congr fun v =>
      and_congr (l u) (and_congr (r v) (a.code_test z _ _ _))
  | inv _ ih =>
    exact exists_congr fun u => and_congr (ih u)
      (and_congr (not_congr (a.code_test u _ _ _)) (a.code_test ⟨1,0,0⟩ _ _ _))

theorem positive (z : GaussianCode) : PointPositive Q e f z ↔ PointPositive Q e g z :=
  and_congr (a.int_less _ _) (a.int_equal _ _)

theorem near (z w : GaussianCode) (n : Nat) :
    PointNear Q e f z w n ↔ PointNear Q e g z w n :=
  a.int_less _ _

theorem encoded (i : X) (z : GaussianCode) (x : X) :
    PointEncoded Q e f i z x ↔ PointEncoded Q e g i z x :=
  exists_congr fun t => and_congr (a.eval t z) (a.gaussian i t x)

theorem within (i x y : X) (z : GaussianCode) :
    PointWithin Q e f i x y z ↔ PointWithin Q e g i x y z :=
  exists_congr fun d => exists_congr fun u => exists_congr fun w =>
    exists_congr fun v => exists_congr fun r =>
    and_congr (a.difference x y d) (and_congr (a.norm d u)
      (and_congr (a.norm w v) (and_congr (a.plus u v r) (a.encoded i z r))))

theorem realizes (i : X) (C : Nat → GaussianCode) (U : Nat → X) :
    Realizes Q e f i C U ↔ Realizes Q e g i C U :=
  forall_congr' fun n => a.encoded i (C n) (U n)

theorem uniform (i : X) : Uniform Q e f i ↔ Uniform Q e g i :=
  forall_congr' fun C => imp_congr
    (forall_congr' fun n => exists_congr fun x => a.encoded i (C n) x)
    (exists_congr fun U => a.realizes i C U)

theorem fast (C : Nat → GaussianCode) : Fast Q e f C ↔ Fast Q e g C :=
  forall_congr' fun n => forall_congr' fun r => forall_congr' fun s =>
    imp_congr (a.nat_le n r) (imp_congr (a.nat_le n s) (a.near (C r) (C s) n))

theorem quick (C : Nat → GaussianCode) : Quick Q e f C ↔ Quick Q e g C :=
  exists_congr fun D => and_congr (a.fast D)
    (forall_congr' fun _ => and_congr (a.int_equal _ _) (a.int_equal _ _))

theorem rapid (i : X) (U : Nat → X) : PointRapid Q e f i U ↔ PointRapid Q e g i U :=
  exists_congr fun C => and_congr (a.realizes i C U) (a.fast C)

theorem tends (i : X) (U : Nat → X) (x : X) :
    PointTends Q e f i U x ↔ PointTends Q e g i U x :=
  forall_congr' fun c => imp_congr (a.positive c) (exists_congr fun m =>
    forall_congr' fun n => imp_congr (a.nat_le m n) (or_congr Iff.rfl (a.within i (U n) x c)))

theorem rapid_to (i : X) (U : Nat → X) (x : X) :
    PointRapidTo Q e f i U x ↔ PointRapidTo Q e g i U x :=
  and_congr (a.rapid i U) (a.tends i U x)

theorem reached (i x : X) : PointReached Q e f i x ↔ PointReached Q e g i x :=
  exists_congr fun U => a.rapid_to i U x

private theorem graph {i : X} {T V : X → X → X → Prop} (h : PointGraph Q e f i T)
    (op : ∀ x y z, T x y z ↔ V x y z) : PointGraph Q e g i V :=
  fun u v w k => (op _ _ _).mp (h ((a.rapid_to i _ _).mpr u) ((a.rapid_to i _ _).mpr v)
    ((a.rapid_to i _ _).mpr w) (fun n => (op _ _ _).mpr (k n)))

private theorem move_tests {i : X} (t : PointTests Q e f i) : PointTests Q e g i := by
  refine ⟨?_,a.graph t.plus a.plus,a.graph t.times a.times,?_,?_⟩
  · intro u hu
    obtain ⟨x,hx⟩ := t.finish ((a.rapid i u).mpr hu)
    exact ⟨x,(a.tends i u x).mp hx⟩
  · intro u v x y hu hv k
    exact (a.star x y).mp (t.conjugate ((a.rapid_to i u x).mpr hu)
      ((a.rapid_to i v y).mpr hv) (fun n => (a.star (u n) (v n)).mpr (k n)))
  · intro x y hx hy h
    exact (or_congr (a.reached i x) (a.reached i y)).mp (t.hit x y hx hy h)

theorem tests (i : X) : PointTests Q e f i ↔ PointTests Q e g i :=
  ⟨a.move_tests,a.symm.move_tests⟩

theorem path_sum (u v z : X) : PathSum Q e f u v z ↔ PathSum Q e g u v z :=
  exists_congr fun w => exists_congr fun n => exists_congr fun m => exists_congr fun j =>
    and_congr (a.times u v w) (and_congr (a.norm u n) (and_congr (a.norm w m)
      (and_congr (a.plus n m j) (a.plus e j z))))

theorem path_zero (i : X) : PathZero Q e f i ↔ PathZero Q e g i :=
  exists_congr fun u => exists_congr fun v => exists_congr fun z =>
    and_congr (a.reached i u) (and_congr (a.reached i v) (and_congr (a.path_sum u v z) Iff.rfl))

theorem sample (u v w l r m n j z y : X) :
    Sample Q e f u v w l r m n j z y ↔ Sample Q e g u v w l r m n j z y :=
  and_congr (a.times u v w) (and_congr (a.star u l) (and_congr (a.star w r)
    (and_congr (a.times l u m) (and_congr (a.times r w n) (and_congr (a.plus m n j)
      (and_congr (a.plus e j z) (a.inverse z y)))))))

private theorem move_path {i u v : X} (h : RapidPath Q e f i u v) : RapidPath Q e g i u v := by
  obtain ⟨U,V,W,L,R,A,B,J,Z,Y,hu,hv,hw,hl,hr,ha,hb,hj,hz,hy,steps⟩ := h
  exact ⟨U,V,W,L,R,A,B,J,Z,Y,(a.rapid_to i U u).mp hu,(a.rapid_to i V v).mp hv,
    (a.rapid i W).mp hw,(a.rapid i L).mp hl,(a.rapid i R).mp hr,(a.rapid i A).mp ha,
    (a.rapid i B).mp hb,(a.rapid i J).mp hj,(a.rapid i Z).mp hz,(a.rapid i Y).mp hy,
    fun n => (a.sample _ _ _ _ _ _ _ _ _ _).mp (steps n)⟩

theorem rapid_path (i u v : X) : RapidPath Q e f i u v ↔ RapidPath Q e g i u v :=
  ⟨a.move_path,a.symm.move_path⟩

theorem weak_lifts (i : X) : WeakLifts Q e f i ↔ WeakLifts Q e g i :=
  forall_congr' fun u => forall_congr' fun v =>
    imp_congr (a.reached i u) (imp_congr (a.reached i v)
      (not_congr (not_congr (a.rapid_path i u v))))

#print axioms integer
#print axioms gaussian
#print axioms encoded
#print axioms uniform
#print axioms quick
#print axioms rapid_to
#print axioms reached
#print axioms tests
#print axioms path_zero
#print axioms rapid_path
#print axioms weak_lifts
end Concise.NativeIncidenceDiagram.LocalBook.Profile.ScalarAgreement
