import ReturnCubicGapBase

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.FieldModel Concise.FieldModel.Base Concise.FieldModel.Ordered

variable {F G H : Type} [Base F] [Base G] [Base H]

/-- On every stage the pointed square cone makes cubing injective. -/
theorem cb_injective {a b : F} (e : a*a*a = b*b*b) : a = b := by
  cases Base.dec (a + -b) Base.zero with
  | isTrue h => exact Quadratic.sub_zero h
  | isFalse h =>
    have z : (a + -b) * ((a + -b)*(a + -b) +
        ((a+b)*(a+b) + ((a+b)*(a+b) + (a+b)*(a+b)))) = Base.zero := by
      calc
        _ = ((a*a*a + a*a*a) + (a*a*a + a*a*a)) +
            -((b*b*b + b*b*b) + (b*b*b + b*b*b)) := by bring_nf
        _ = Base.zero := by rw [e,addN]
    have sq := pos_square (a+b)
    exact Quadratic.sub_zero (Quadratic.sq_zero (pos_cancel _ _ (pos_square (a + -b))
      (pos_add _ _ sq (pos_add _ _ sq sq)) (Quadratic.factor_zero h z)))

/-- No element outside the image has its cube in the image. -/
def cb_reflect (i : Emb F G) : Prop :=
  ∀ (x : G) (a : F), x*x*x = i.send a → ∃ y : F, y*y*y = a ∧ i.send y = x

/-- Conjugating a cube in the base leaves it fixed, hence fixes the root. -/
theorem cb_extension (s : Total F) (D : Rad F) : cb_reflect (emb s D) := by
  rintro ⟨a,b⟩ r h
  have re : (a*a + D.d*(b*b))*a + D.d*((a*b+b*a)*b) = r :=
    congrArg Ext.re h
  have im : (a*a + D.d*(b*b))*b + (a*b+b*a)*a = Base.zero :=
    congrArg Ext.im h
  have h' : (Ext.mk a (-b) : Ext s D) * Ext.mk a (-b) * Ext.mk a (-b) =
      (emb s D).send r := by
    apply Concise.FieldModel.Ordered.coordinates
    · change (a*a + D.d*(-b * -b))*a + D.d*((a * -b + -b*a) * -b) = r
      exact Eq.trans (by bring_nf) re
    · change (a*a + D.d*(-b * -b)) * -b + (a * -b + -b*a)*a = Base.zero
      exact Eq.trans (by bring_nf) ((congrArg (fun t : F => -t) im).trans neg_zero)
  have nb : -b = b := congrArg Ext.im (cb_injective (h'.trans h.symm))
  have z := addN b
  rw [nb] at z
  have bz : b = Base.zero := Quadratic.sq_zero (pos_cancel _ _ (pos_square b) (pos_square b)
    (by change b*b + b*b = Base.zero; rw [← mulD,z,Base.mul_zero]))
  subst b
  refine ⟨a,?_,rfl⟩
  apply (emb s D).inj
  rw [(emb s D).mul,(emb s D).mul]
  exact h

theorem cb_comp {i : Emb F G} {j : Emb G H} (h : cb_reflect i) (k : cb_reflect j) :
    cb_reflect (combineEmb i j) := by
  intro x a e
  obtain ⟨y,hy,ey⟩ := k x (i.send a) e
  obtain ⟨z,hz,ez⟩ := h y a hy
  exact ⟨z,hz,(congrArg j.send ez).trans ey⟩

theorem cb_insert (A : Floor) (x : A.L.F) : cb_reflect (insertRoot A x).map := by
  let P : Insertion A x → Prop := fun d => cb_reflect d.map
  change P (insertRoot A x)
  unfold insertRoot
  dsimp only
  split
  · cases Roots.find x with
    | inl y => exact fun a _ h => ⟨a,h,rfl⟩
    | inr m => exact cb_extension A.order ⟨x,by assumption,m.down⟩
  · exact fun a _ h => ⟨a,h,rfl⟩

theorem cb_both (A : Floor) (x : A.L.F) : cb_reflect (both A x).map :=
  cb_comp (cb_insert A x) (cb_insert (insertRoot A x).B ((insertRoot A x).map.send (Base.one+x*x)))

theorem cb_step (n : Nat) : cb_reflect (series.emb n) :=
  cb_both (Concise.FieldModel.Ordered.levels n).A ((Concise.FieldModel.Ordered.levels n).get n)

/-- Descend a representative one step at a time until reaching the stage
    containing its cube. The descent preserves the very same root in the union. -/
theorem cb_finite (n m : Nat) (a : series.At n) (x : series.At (n+m))
    (e : series.atStage (n+m) (x*x*x) = series.atStage n a) :
    ∃ y : series.At n, y*y*y = a ∧ series.atStage n y = series.atStage (n+m) x := by
  induction m with
  | zero => exact ⟨x,series.at_inj n e,rfl⟩
  | succ m ih =>
    obtain ⟨b,hb⟩ : ∃ b : series.At (n+m), series.atStage (n+m) b = series.atStage n a := by
      clear e x ih
      induction m with
      | zero => exact ⟨a,rfl⟩
      | succ m ih =>
        obtain ⟨b,hb⟩ := ih
        exact ⟨(series.emb (n+m)).send b,(series.embed_next (n+m) b).trans hb⟩
    have h : x*x*x = (series.emb (n+m)).send b :=
      series.at_inj (n+m+1) (e.trans ((series.embed_next (n+m) b).trans hb).symm)
    obtain ⟨z,hz,ez⟩ := cb_step (n+m) x b h
    obtain ⟨y,hy,ey⟩ := ih z ((congrArg (series.atStage (n+m)) hz).trans hb)
    exact ⟨y,hy,ey.trans ((series.embed_next (n+m) z).symm.trans
      (congrArg (series.atStage (n+m+1)) ez))⟩

/-- In the union every stage already contains all cube roots of its elements. -/
theorem cb_descend (n : Nat) (a : series.At n) (x : Euclid.Line)
    (e : x*x*x = series.atStage n a) :
    ∃ y : series.At n, y*y*y = a ∧ series.atStage n y = x := by
  let m := index (series.key x)
  let z := series.read (n+m) (series.key x)
  have ez : series.atStage (n+m) z = x := series.read_key x (Nat.le_add_left m n)
  have eq : series.atStage (n+m) (z*z*z) = series.atStage n a := by
    rw [← series.at_mul,← series.at_mul,ez]
    exact e
  obtain ⟨y,hy,ey⟩ := cb_finite n m a z eq
  exact ⟨y,hy,ey.trans ez⟩

theorem cb_series (h : cb_missing Rational.Q) :
    ∀ x : Euclid.Line, x*x*x ≠ Concise.ClaudeModel.Fld.one + Concise.ClaudeModel.Fld.one := by
  intro x e
  change series.mul (series.mul x x) x = series.add series.one series.one at e
  rw [series.one_at 0,series.at_add] at e
  obtain ⟨a,ha,_⟩ := cb_descend 0 (Base.one + Base.one) x e
  exact h a ha

#print axioms cb_injective
#print axioms cb_reflect
#print axioms cb_extension
#print axioms cb_comp
#print axioms cb_insert
#print axioms cb_both
#print axioms cb_step
#print axioms cb_finite
#print axioms cb_descend
#print axioms cb_series
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
