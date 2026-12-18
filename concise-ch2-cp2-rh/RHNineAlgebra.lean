import RHNineRead

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Nine

variable {s : Bool} {x y z a : Pt}

theorem nine_algebra_live :
    ¬ CalBlank (CalAxis (E s)) I ∧ ¬ CalBlank (CalAxis (E s)) J ∧
      ¬ CalBlank (CalAxis (E s)) D := by
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
  · have bad : F.p = F.z := congrArg Prod.fst (nine_blank.mp h)
    cases bad
  · have bad : F.p = F.z := congrArg Prod.snd (nine_blank.mp h)
    cases bad
  have bad : F.p = F.z := congrArg Prod.fst (nine_blank.mp h)
  cases bad

/-- On opposite axes neutrality fixes each coordinate. Compare
    arbitrary inputs with those axis inputs along the diagonal. -/
theorem nine_probe_sum {T : Pt → Pt → Pt → Prop}
    (h : CalProbe (CalAxis (E s)) (E s) T) (xyz : T x y z) :
    plus z.1 z.2 = plus (plus x.1 x.2) (plus y.1 y.2) := by
  obtain ⟨ni,nj,nd⟩ := nine_algebra_live (s := s)
  let p := axis (plus x.1 x.2)
  let q : Pt := (F.z,plus y.1 y.2)
  obtain ⟨r,pq⟩ := h.1 p q
  have zero := h.2.1 (o := O) (nine_blank.mpr rfl)
  have rp : r.1 = p.1 := nine_i.mp (h.2.2 (x:=p) (y:=q) (u:=p) (v:=O) ni (nine_i.mpr rfl) (nine_i.mpr rfl)
    pq (zero p).2)
  have rq : r.2 = q.2 := nine_j.mp (h.2.2 (x:=p) (y:=q) (u:=O) (v:=q) nj (nine_j.mpr rfl) (nine_j.mpr rfl)
    pq (zero q).1)
  have xp : E s D x p := nine_d.mpr (plus_zero _).symm
  have yq : E s D y q := nine_d.mpr (zero_plus _).symm
  exact (nine_d.mp (h.2.2 nd xp yq xyz pq)).trans (plus_congr rp rq)

theorem nine_add : CalAdd (CalAxis (E s)) (E s) x y z ↔ z = add x y := by
  constructor
  · rintro ⟨T,h,xyz⟩
    obtain ⟨ni,nj,_⟩ := nine_algebra_live (s := s)
    have zz := (h.2.1 (o := O) (nine_blank.mpr rfl) O).1
    obtain ⟨p,tp⟩ := h.1 (axis x.1) (axis y.1)
    obtain ⟨q,tq⟩ := h.1 (F.z,x.2) (F.z,y.2)
    have zp := nine_i.mp (h.2.2 (x:=x) (y:=y) (u:=axis x.1) (v:=axis y.1) ni (nine_i.mpr rfl) (nine_i.mpr rfl) xyz tp)
    have zq := nine_j.mp (h.2.2 (x:=x) (y:=y) (u:=(F.z,x.2)) (v:=(F.z,y.2)) nj (nine_j.mpr rfl) (nine_j.mpr rfl) xyz tq)
    have p0 := nine_j.mp (h.2.2 (x:=axis x.1) (y:=axis y.1) (u:=O) (v:=O) nj (nine_j.mpr rfl) (nine_j.mpr rfl) tp zz)
    have q0 := nine_i.mp (h.2.2 (x:=(F.z,x.2)) (y:=(F.z,y.2)) (u:=O) (v:=O) ni (nine_i.mpr rfl) (nine_i.mpr rfl) tq zz)
    apply Prod.ext
    · calc
        z.1 = p.1 := zp
        _ = plus p.1 F.z := (plus_zero _).symm
        _ = plus p.1 p.2 := plus_congr rfl p0.symm
        _ = plus (plus x.1 F.z) (plus y.1 F.z) := nine_probe_sum h tp
        _ = plus x.1 y.1 := plus_congr (plus_zero _) (plus_zero _)
    calc
      z.2 = q.2 := zq
      _ = plus F.z q.2 := (zero_plus _).symm
      _ = plus q.1 q.2 := plus_congr q0.symm rfl
      _ = plus (plus F.z x.2) (plus F.z y.2) := nine_probe_sum h tq
      _ = plus x.2 y.2 := plus_congr (zero_plus _) (zero_plus _)
  intro eq
  refine ⟨fun p q t => t = add p q,⟨fun _ _ => ⟨_,rfl⟩,?_,?_⟩,eq⟩
  · intro o blank p
    have h := nine_blank.mp blank
    subst o
    exact ⟨(zero_add p).symm,(add_zero p).symm⟩
  intro k p q r t u v live pq rt pr qt
  have nk : k ≠ O := fun h => live (nine_blank.mpr h)
  exact (nine_read nk).mpr ((congrArg (dot k) pr).trans ((dot_add k p r).trans
    ((plus_congr ((nine_read nk).mp pq) ((nine_read nk).mp rt)).trans
      ((dot_add k q t).symm.trans (congrArg (dot k) qt.symm)))))

/-- The diagonal readings of O, I and D cover all three residues.
    I and J have equal diagonal reading, so the two axis factors agree. -/
theorem nine_mul : CalMul (CalAxis (E s)) (E s) I O a x y ↔
    ∃ c, a = axis c ∧ y = scale c x := by
  constructor
  · rintro ⟨N,total,pass,oo,ia,xy⟩
    obtain ⟨ni,nj,nd⟩ := nine_algebra_live (s := s)
    have a0 : a.2 = F.z := nine_j.mp (pass nj ia oo (nine_j.mpr rfl))
    obtain ⟨b,jb⟩ := total J
    have b0 : b.1 = F.z := nine_i.mp (pass ni jb oo (nine_i.mpr rfl))
    have ba : b.2 = a.1 := calc
      b.2 = plus F.z b.2 := (zero_plus _).symm
      _ = plus b.1 b.2 := plus_congr b0.symm rfl
      _ = plus a.1 a.2 := nine_d.mp (pass nd jb ia (nine_d.mpr rfl))
      _ = plus a.1 F.z := plus_congr rfl a0
      _ = a.1 := plus_zero _
    obtain ⟨d,dd⟩ := total D
    have di : d.1 = a.1 := nine_i.mp (pass ni dd ia (nine_i.mpr rfl))
    have dj : d.2 = a.1 := (nine_j.mp (pass nj dd jb (nine_j.mpr rfl))).trans ba
    have test (t : F) : ∃ p q, N p q ∧ plus p.1 p.2 = t ∧ plus q.1 q.2 = times a.1 t := by
      cases t with
      | z => exact ⟨O,O,oo,rfl,(times_zero _).symm⟩
      | p =>
        have h (c : F) : plus c F.z = times c F.p := by cases c <;> rfl
        exact ⟨I,a,ia,rfl,(plus_congr rfl a0).trans (h _)⟩
      | m =>
        have h (c : F) : plus c c = times c F.m := by cases c <;> rfl
        exact ⟨D,d,dd,rfl,(plus_congr di dj).trans (h _)⟩
    have diag {p q : Pt} (pq : N p q) : plus q.1 q.2 = times a.1 (plus p.1 p.2) := by
      obtain ⟨u,v,uv,r,t⟩ := test (plus p.1 p.2)
      exact (nine_d.mp (pass nd pq uv (nine_d.mpr r.symm))).trans t
    obtain ⟨p,tp⟩ := total (axis x.1)
    obtain ⟨q,tq⟩ := total (F.z,x.2)
    have yp := nine_i.mp (pass ni xy tp (nine_i.mpr rfl))
    have yq := nine_j.mp (pass nj xy tq (nine_j.mpr rfl))
    have p0 := nine_j.mp (pass nj tp oo (nine_j.mpr rfl))
    have q0 := nine_i.mp (pass ni tq oo (nine_i.mpr rfl))
    refine ⟨a.1,Prod.ext rfl a0,Prod.ext ?_ ?_⟩
    · calc
        y.1 = p.1 := yp
        _ = plus p.1 F.z := (plus_zero _).symm
        _ = plus p.1 p.2 := plus_congr rfl p0.symm
        _ = times a.1 (plus x.1 F.z) := diag tp
        _ = times a.1 x.1 := congrArg (times a.1) (plus_zero _)
    calc
      y.2 = q.2 := yq
      _ = plus F.z q.2 := (zero_plus _).symm
      _ = plus q.1 q.2 := plus_congr q0.symm rfl
      _ = times a.1 (plus F.z x.2) := diag tq
      _ = times a.1 x.2 := congrArg (times a.1) (zero_plus _)
  rintro ⟨c,ca,cy⟩
  refine ⟨fun p q => q = scale c p,fun _ => ⟨_,rfl⟩,?_,(scale_zero c).symm,
    ca.trans (scale_i c).symm,cy⟩
  intro k p q u v live pu qv pq
  have nk : k ≠ O := fun h => live (nine_blank.mpr h)
  exact (nine_read nk).mpr ((congrArg (dot k) pu).trans ((dot_scale k c p).trans
    ((congrArg (times c) ((nine_read nk).mp pq)).trans
      ((dot_scale k c q).symm.trans (congrArg (dot k) qv.symm)))))

#print axioms nine_algebra_live
#print axioms nine_probe_sum
#print axioms nine_add
#print axioms nine_mul
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Nine
