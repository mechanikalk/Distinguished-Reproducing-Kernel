import NativeCodeInteger

/-! Equality is read by testing whether a difference is the origin.
Comparison of signed terms and order of numeral indices transfer without
a table inclusion. The final theorem separately compares the resulting
point order with the order on the indexing type. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Numeral Plus Times Opposite Difference)
variable {X Y : Type} {Q : X → X → Prop} {R : Y → Y → Prop}
variable {e f i x y z : X} {a b c p q : Y}

theorem SignedMatch.unique (h : Three Q e f i) (k : Three R a b c)
    (g : SignedMatch Q e f R a b x p) (j : SignedMatch Q e f R a b x q) : p=q := by
  obtain ⟨_,l,u,_,_⟩ := h.ground
  obtain ⟨_,m,v,_,_⟩ := k.ground
  obtain ⟨_,ho⟩ := u.origin
  obtain ⟨_,hz⟩ := v.origin
  obtain ⟨_,d⟩ := m.solve hz (j.flip.radial k) (g.flip.radial k)
  have both := SignedMatch.sub h k g j (l.plus_zero (g.radial h) ho) d
  exact m.single hz d (m.plus_zero (j.flip.radial k) (both.zero h ho))

theorem int_match (h : Three Q e f i) (k : Three R a b c)
    {t : IntegerTerm} (du : IntegerTerm.Draw Q e f t x)
    (dv : IntegerTerm.Draw R a b t p) : SignedMatch Q e f R a b x p := by
  induction t generalizing x p with
  | lit j => exact ⟨j,du,dv⟩
  | nat n => exact SignedMatch.natural (n:=n) du dv
  | one =>
    change x=e at du
    change p=a at dv
    subst x p
    obtain ⟨_,l,u,_,_⟩ := h.ground
    obtain ⟨_,m,v,_,_⟩ := k.ground
    obtain ⟨o,ho⟩ := u.origin
    obtain ⟨w,hw⟩ := v.origin
    exact SignedMatch.natural (n:=1) ⟨o,ho,l.commute ho (l.plus_zero (.inl rfl) ho)⟩
      ⟨w,hw,m.commute hw (m.plus_zero (.inl rfl) hw)⟩
  | neg _ ih =>
    obtain ⟨_,dx,ou⟩ := du
    obtain ⟨_,dp,ov⟩ := dv
    exact SignedMatch.neg h k (ih dx dp) ou ov
  | add _ _ ih jh =>
    obtain ⟨_,dx,_,dy,s⟩ := du
    obtain ⟨_,dp,_,dq,t⟩ := dv
    exact SignedMatch.add h k (ih dx dp) (jh dy dq) s t
  | sub _ _ ih jh =>
    obtain ⟨_,dx,_,dy,s⟩ := du
    obtain ⟨_,dp,_,dq,t⟩ := dv
    exact SignedMatch.sub h k (ih dx dp) (jh dy dq) s t
  | mul _ _ ih jh =>
    obtain ⟨_,dx,_,dy,s⟩ := du
    obtain ⟨_,dp,_,dq,t⟩ := dv
    exact SignedMatch.mul h k (ih dx dp) (jh dy dq) s t

private theorem transfer (h : Three Q e f i) (k : Three R a b c)
    {u v : IntegerTerm} (eq : IntegerTerm.Equal Q e f u v) : IntegerTerm.Equal R a b u v := by
  obtain ⟨_,du,dv⟩ := eq
  obtain ⟨_,pu,_⟩ := int_exists k u
  obtain ⟨_,pv,_⟩ := int_exists k v
  exact ⟨_,SignedMatch.unique h k (int_match h k du pu) (int_match h k dv pv) ▸ pu,pv⟩

theorem int_equal_iff (h : Three Q e f i) (k : Three R a b c) (u v : IntegerTerm) :
    IntegerTerm.Equal Q e f u v ↔ IntegerTerm.Equal R a b u v :=
  ⟨transfer h k,transfer k h⟩

private theorem add_gap (Q : X → X → Prop) (e f : X) (u v : IntegerTerm) :
    IntegerTerm.Less Q e f u v ↔ ∃ n : Nat, IntegerTerm.Equal Q e f (.add u (.nat n.succ)) v := by
  constructor
  · rintro ⟨x,dx,y,dy,n,z,hz,add⟩
    exact ⟨n,y,⟨x,dx,z,hz,add⟩,dy⟩
  · rintro ⟨n,y,⟨x,dx,z,hz,add⟩,dy⟩
    exact ⟨x,dx,y,dy,n,z,hz,add⟩

theorem int_less_iff (h : Three Q e f i) (k : Three R a b c) (u v : IntegerTerm) :
    IntegerTerm.Less Q e f u v ↔ IntegerTerm.Less R a b u v :=
  (add_gap Q e f u v).trans ((exists_congr fun _ => int_equal_iff h k _ _).trans
    (add_gap R a b u v).symm)

private theorem le_reading (Q : X → X → Prop) (e f : X) (n m : Nat) :
    PointNatLE Q e f n m ↔ IntegerTerm.Equal Q e f (.nat n) (.nat m) ∨
      IntegerTerm.Less Q e f (.nat n) (.nat m) := by
  constructor
  · rintro ⟨x,dx,y,dy,eq|lt⟩
    · exact .inl ⟨y,eq ▸ dx,dy⟩
    · exact .inr ⟨x,dx,y,dy,lt⟩
  · rintro (⟨x,dx,dy⟩|⟨x,dx,y,dy,lt⟩)
    · exact ⟨x,dx,x,dy,.inl rfl⟩
    · exact ⟨x,dx,y,dy,.inr lt⟩

theorem nat_le_iff (h : Three Q e f i) (k : Three R a b c) (n m : Nat) :
    PointNatLE Q e f n m ↔ PointNatLE R a b n m :=
  (le_reading Q e f n m).trans ((or_congr (int_equal_iff h k _ _) (int_less_iff h k _ _)).trans
    (le_reading R a b n m).symm)

private theorem advance (h : Three Q e f i) {n j : Nat}
    (du : Numeral Q e f n x) (dv : Numeral Q e f j y) (s : Plus Q e f x y z) :
    ∃ m, n ≤ m ∧ Numeral Q e f m z := by
  obtain ⟨_,l,u,_,_⟩ := h.ground
  obtain ⟨_,ho⟩ := u.origin
  have hx := numeral_radial du
  refine Nat.rec (motive := fun t => ∀ {y z}, Numeral Q e f t y → Plus Q e f x y z →
    ∃ m, n ≤ m ∧ Numeral Q e f m z) ?_ ?_ j dv s
  · intro _ _ hy sum
    exact ⟨n,.refl,l.single ho (l.plus_zero hx hy) sum ▸ du⟩
  · intro t ih y z hy sum
    obtain ⟨_,dc,step⟩ := hy
    obtain ⟨w,add⟩ := l.sum_exists ho hx (numeral_radial dc)
    obtain ⟨_,inc⟩ := l.sum_exists ho add.1 (.inl rfl)
    obtain ⟨m,le,dw⟩ := ih dc add
    exact ⟨m.succ,.step le,w,dw,l.single ho (l.transport ho add step inc) sum ▸ inc⟩

theorem nat_le_external (h : Three Q e f i) (n m : Nat) :
    PointNatLE Q e f n m ↔ n ≤ m := by
  have pr := pressure_iff.mpr h
  have frame := Axis.from_pressure pr
  constructor
  · rintro ⟨_,dx,_,dy,eq|⟨_,_,du,s⟩⟩
    · exact Nat.le_of_eq ((Axis.numeral_iff frame dx dy).mp eq)
    · obtain ⟨_,le,dt⟩ := advance h dx du s
      exact (Axis.numeral_iff frame dt dy).mp rfl ▸ le
  · intro le
    obtain ⟨x,dx⟩ := Axis.number frame n
    induction le with
    | refl => exact ⟨x,dx,x,dx,.inl rfl⟩
    | step _ ih => exact pr.step ih

#print axioms SignedMatch.unique
#print axioms int_match
#print axioms int_equal_iff
#print axioms int_less_iff
#print axioms nat_le_iff
#print axioms nat_le_external
end Concise.NativeIncidenceDiagram.LocalBook.Profile
