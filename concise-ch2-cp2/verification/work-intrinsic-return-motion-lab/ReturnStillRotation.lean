import ReturnMotionBlank

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

/-- Reflection follows for each occupied ternary partition,
even when other partitions are only preserved forwards. -/
theorem still_compare (sym : ∀ x y, Q x y → Q y x) (d : mt_st_dir Q a b)
    (m : pmx_map Q M) (xu : M x u) (yv : M y v) :
    Same Q a x y ↔ Same Q a u v := by
  have k : ¬ Origin Q a := fun n => n a d.1
  refine ⟨m.2.2 k xu yv,?_⟩
  intro p
  obtain ⟨t,bt⟩ := d.2.2.2.1
  have tb := sym _ _ bt
  have qb := mt_st_quiet sym d d.2.1 d.2.2.1
  have cover (i : X) : Same Q a i a ∨ Same Q a i b ∨ Same Q a i t :=
    (d.2.2.2.2.2.2 i).elim (fun ia => .inl (rb_shift_meet sym ia d.1))
      (fun z => .inr (z.elim (fun ib => .inr (mt_st_both sym d ib tb))
        (fun qi => .inl (mt_equal sym d (.inr (.inr ⟨qi,qb⟩))))))
  have ab : ¬ Same Q a a b := fun h => d.2.1 ((h _ (.inl rfl)).mp d.1)
  have at' : ¬ Same Q a a t := fun h => mt_st_disjoint sym d ((h _ (.inl rfl)).mp d.1) tb
  have bt' : ¬ Same Q a b t := fun h => d.2.2.1 ((h _ (.inr d.2.2.2.2.1)).mpr tb)
  have nn : ¬¬ Same Q a x y := fun bad =>
    pmr_three (Same Q a) (fun h i ri => (h i ri).symm)
      (fun h j i ri => (h i ri).trans (j i ri)) cover ab at' bt' m.2.1
      (fun l r => m.2.2 k l r) xu yv bad p
  obtain ⟨T,choice,r⟩ := mt_st_class sym d x
  apply (r y).mpr
  have test : ¬¬ T y := fun neg => nn fun s => neg ((r y).mp s)
  rcases choice with rfl|rfl|rfl
  · rcases d.2.2.2.2.2.2 y with h|h|h
    · exact h
    · exact (test fun z => mt_st_disjoint sym d z h).elim
    exact (test (h a (.inl rfl))).elim
  · rcases d.2.2.2.2.2.2 y with h|h|h
    · exact (test (mt_st_disjoint sym d h)).elim
    · exact h
    exact (test (h b (.inr d.2.2.2.2.1))).elim
  exact fun i ri yi => test fun off => off i ri yi

/-- Only the forward displacement law is used on arbitrary directions. -/
def still_rot (Q M : X → X → Prop) :=
  pmx_map Q M ∧ ∀ a b, mt_st_dir Q a b →
    (∀ x y, M x y → Same Q a x y) ∨
    (∀ x y, M x y → (Q x a ↔ Q y b) ∧ (Q x b ↔ sx_quiet Q a y) ∧
      (sx_quiet Q a x ↔ Q y a)) ∨
    (∀ x y, M x y → (Q x a ↔ sx_quiet Q a y) ∧ (Q x b ↔ Q y a) ∧
      (sx_quiet Q a x ↔ Q y b))

theorem still_permute (sym : ∀ x y, Q x y → Q y x) (d : mt_st_dir Q a b)
    (m : pmx_map Q M) :
    ∃ U V W : X → Prop, U ≠ V ∧ U ≠ W ∧ V ≠ W ∧
    (U=(fun x => Q x a) ∨ U=(fun x => Q x b) ∨ U=sx_quiet Q a) ∧
    (V=(fun x => Q x a) ∨ V=(fun x => Q x b) ∨ V=sx_quiet Q a) ∧
    (W=(fun x => Q x a) ∨ W=(fun x => Q x b) ∨ W=sx_quiet Q a) ∧
      ∀ x y, M x y → (Q x a ↔ U y) ∧ (Q x b ↔ V y) ∧ (sx_quiet Q a x ↔ W y) := by
  obtain ⟨t,bt⟩ := d.2.2.2.1
  have tb := sym _ _ bt
  obtain ⟨u,au⟩ := m.1 a
  obtain ⟨v,tv⟩ := m.1 t
  obtain ⟨w,bw⟩ := m.1 b
  obtain ⟨U,r,h⟩ := mt_st_class sym d u
  obtain ⟨V,s,i⟩ := mt_st_class sym d v
  obtain ⟨W,p,j⟩ := mt_st_class sym d w
  have qb := mt_st_quiet sym d d.2.1 d.2.2.1
  have map (x y : X) (xy : M x y) :
      (Q x a ↔ U y) ∧ (Q x b ↔ V y) ∧ (sx_quiet Q a x ↔ W y) := by
    refine ⟨Iff.trans ?_ ((still_compare sym d m au xy).trans (h y)),
      Iff.trans ?_ ((still_compare sym d m tv xy).trans (i y)),
      Iff.trans ?_ ((still_compare sym d m bw xy).trans (j y))⟩
    · exact ⟨rb_shift_meet sym d.1,fun h => (h _ (.inl rfl)).mp d.1⟩
    · exact ⟨mt_st_both sym d tb,fun h => (h b (.inr d.2.2.2.2.1)).mp tb⟩
    exact ⟨fun qx t rt => ⟨fun z => (qb _ rt z).elim,fun z => (qx _ rt z).elim⟩,
      fun h t rt xt => qb t rt ((h _ rt).mpr xt)⟩
  have u0 := map _ _ au
  have v0 := map _ _ tv
  refine ⟨U,V,W,?_,?_,?_,r,s,p,map⟩
  · intro eq
    exact mt_st_disjoint sym d d.1 (u0.2.1.mpr (eq ▸ u0.1.mp d.1))
  · intro eq
    exact (u0.2.2.mpr (eq ▸ u0.1.mp d.1)) a (.inl rfl) d.1
  intro eq
  exact (v0.2.2.mpr (eq ▸ v0.2.1.mp tb)) b (.inr d.2.2.2.2.1) tb

theorem still_square (sym : ∀ x y, Q x y → Q y x) (m : pmx_map Q M) :
    still_rot Q (Chain M M) := by
  refine ⟨pmx_join m m,?_⟩
  intro a b d
  obtain ⟨U,V,W,uv,uw,vw,r,s,t,h⟩ := still_permute sym d m
  rcases r with rfl|rfl|rfl <;> rcases s with rfl|rfl|rfl <;> rcases t with rfl|rfl|rfl
  all_goals try first | exact (uv rfl).elim | exact (uw rfl).elim | exact (vw rfl).elim
  · left
    rintro x y ⟨z,xz,zy⟩
    exact mt_st_same sym d ((h _ _ xz).1.trans (h _ _ zy).1)
      ((h _ _ xz).2.1.trans (h _ _ zy).2.1)
  · left
    rintro x y ⟨z,xz,zy⟩
    exact mt_st_same sym d ((h _ _ xz).1.trans (h _ _ zy).1)
      ((h _ _ xz).2.1.trans (h _ _ zy).2.2)
  · left
    rintro x y ⟨z,xz,zy⟩
    exact mt_st_same sym d ((h _ _ xz).1.trans (h _ _ zy).2.1)
      ((h _ _ xz).2.1.trans (h _ _ zy).1)
  · right
    right
    rintro x y ⟨z,xz,zy⟩
    exact ⟨(h _ _ xz).1.trans (h _ _ zy).2.1,
      (h _ _ xz).2.1.trans (h _ _ zy).2.2,(h _ _ xz).2.2.trans (h _ _ zy).1⟩
  · right
    left
    rintro x y ⟨z,xz,zy⟩
    exact ⟨(h _ _ xz).1.trans (h _ _ zy).2.2,
      (h _ _ xz).2.1.trans (h _ _ zy).1,(h _ _ xz).2.2.trans (h _ _ zy).2.1⟩
  left
  rintro x y ⟨z,xz,zy⟩
  exact mt_st_same sym d ((h _ _ xz).1.trans (h _ _ zy).2.2)
    ((h _ _ xz).2.1.trans (h _ _ zy).2.1)

theorem still_mobile (sym : ∀ x y, Q x y → Q y x) (d : mt_st_dir Q a b)
    (m : still_rot Q M) (uv : M u v) (h : ¬ Same Q a u v) :
    ∀ x y, M x y → ¬ Same Q a x y := by
  intro x y xy p
  have r := p a (.inl rfl)
  have s := p b (.inr d.2.2.2.2.1)
  rcases m.2 a b d with g|g|g
  · exact h (g _ _ uv)
  · obtain ⟨ab,bq,qa⟩ := g x y xy
    rcases d.2.2.2.2.2.2 x with xa|xb|q
    · exact mt_st_disjoint sym d (r.mp xa) (ab.mp xa)
    · exact bq.mp xb _ (.inr d.2.2.2.2.1) (s.mp xb)
    exact q _ (.inl rfl) (r.mpr (qa.mp q))
  obtain ⟨aq,ba,qb⟩ := g x y xy
  rcases d.2.2.2.2.2.2 x with xa|xb|q
  · exact aq.mp xa _ (.inl rfl) (r.mp xa)
  · exact mt_st_disjoint sym d (ba.mp xb) (s.mp xb)
  exact q _ (.inr d.2.2.2.2.1) (s.mpr (qb.mp q))

theorem still_exchange (sym : ∀ x y, Q x y → Q y x) (d : mt_st_dir Q a b)
    (m : pmx_map Q M) (ab : M a b) (ba : M b a) (xy : M x y) :
    (¬ Q x b → ¬ Q y b) ∧ (¬ Q x b → ¬ Same Q a x y) := by
  have qb := mt_st_quiet sym d d.2.1 d.2.2.1
  have nope (p : ¬ Q x b) : ¬ Q y b ∧ ¬ Same Q a x y := by
    rcases d.2.2.2.2.2.2 x with xa|xb|q
    · have by' := (still_compare sym d m ab xy).mp (rb_shift_meet sym d.1 xa)
      exact ⟨fun yb => d.2.2.1 ((by' b (.inr d.2.2.2.2.1)).mpr yb),
        fun h => d.2.1 ((by' a (.inl rfl)).mpr ((h a (.inl rfl)).mp xa))⟩
    · exact (p xb).elim
    have bx : Same Q a b x := fun t rt =>
      ⟨fun h => (qb _ rt h).elim,fun h => (q _ rt h).elim⟩
    have ya := ((still_compare sym d m ba xy).mp bx a (.inl rfl)).mp d.1
    exact ⟨mt_st_disjoint sym d ya,fun h => q _ (.inl rfl) ((h a (.inl rfl)).mpr ya)⟩
  exact ⟨fun h => (nope h).1,fun h => (nope h).2⟩

theorem still_product (sym : ∀ x y, Q x y → Q y x) (d : mt_st_dir Q a b)
    (m : pmx_map Q M) (ab : M a b) (ba : M b a)
    (n : pmx_map Q N) (tu : N t u) (ut : N u t)
    (tb : Q t b) (off : ¬ Q u b) :
    ∃ G, still_rot Q G ∧ ∀ x y, G x y → ¬ Same Q a x y := by
  obtain ⟨v,uv⟩ := m.1 u
  obtain ⟨w,vw⟩ := n.1 v
  obtain ⟨z,wz⟩ := m.1 w
  have wb : ¬ Q w b := fun hit =>
    (still_exchange sym d m ab ba uv).2 off
      ((still_compare sym d n ut vw).mpr (mt_st_both sym d tb hit))
  have zb := (still_exchange sym d m ab ba wz).1 wb
  have motion := still_square sym (pmx_join n m)
  have tz : Chain (Chain N M) (Chain N M) t z := ⟨v,⟨u,tu,uv⟩,w,vw,wz⟩
  exact ⟨_,motion,still_mobile sym d motion tz (fun h => zb ((h b (.inr d.2.2.2.2.1)).mp tb))⟩

#print axioms still_compare
#print axioms still_rot
#print axioms still_permute
#print axioms still_square
#print axioms still_mobile
#print axioms still_exchange
#print axioms still_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
