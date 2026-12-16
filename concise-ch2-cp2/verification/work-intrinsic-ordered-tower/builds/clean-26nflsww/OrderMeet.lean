import OrderDraw

/- Two incidence balls bound the separation of their endpoints.
   The estimate works on every complexification of a fixed ground
   field and does not require existence of intersections. -/
set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.FieldModel
open ClaudeModel ClaudeModel.Fld
open NativeIncidencePlane (Origin Radial Plus Times Inverse Opposite)
open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidenceDiagram.LocalBook.Profile.Continuity
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Fibres
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
namespace Mesh

open NativeIncidencePlane (Numeral)
open NativeIncidenceDiagram (GaussianCode PointEncoded IntegerReading)
variable {F : Type} [Fld F]


theorem mark_count (fix : ∀ x : F, x†=x) :
    letI := Cplx.field fix
    ∀ {P : Pt (Cplx F) → Pt (Cplx F) → Prop}, Equivalent Q P →
      ∀ n : Nat, Mark P pe (Cplx.ofReal (count F n),𝟘) := by
  letI := Cplx.field fix
  intro P eq n
  have p := (move_tests (model_tests (Cplx F)) eq).1.geometry.spine
  induction n with
  | zero => exact .zero p.origin
  | succ n ih =>
    exact ih.step ((p.incidence.projective_plus p.moves _ _ _).mpr
      (draw_plus fix (count F n) 𝟙 P eq))

theorem meeting_unit (fix : ∀ x : F, x†=x) :
    letI := Cplx.field fix
    ∀ {P : Pt (Cplx F) → Pt (Cplx F) → Prop}, Equivalent Q P →
      ∀ {x}, Intersects P pe (Basis.Still P pe pe) x →
        x.1.re = 𝟙 → x.1.im = 𝟘 → x=pe := by
  letI := Cplx.field fix
  intro P eq x hit re im
  have along {a b r : Pt (Cplx F)} (h : Flow.Ball P pe a b r)
      (ra : Radial P pe a) : Radial P pe b := by
    rcases h with rfl|⟨_,_,_,_,sub,_⟩
    · exact ra
    exact sub.1
  have m : Mark P pe po := .zero ((eq.origin _).mp (origin_iff'.mpr rfl))
  obtain ⟨_,_,_,b,c⟩ := hit po m pe ⟨m,rfl⟩
  have rx := along c (along b (.inl rfl))
  obtain ⟨a,rfl⟩ := (model_axis_iff x).mp ((eq.radial _ _).mpr rx)
  exact pair_eq (Cplx.ext re im) rfl

theorem meet_gap (fix : ∀ x : F, x†=x) :
    letI := Cplx.field fix
    ∀ {P : Pt (Cplx F) → Pt (Cplx F) → Prop}, Equivalent Q P →
    ∀ {x y : Pt (Cplx F)} {r : F}, Square r →
      Flow.Ball P pe x y (Cplx.ofReal r,𝟘) →
        ∃ w : F, (x.1.re + -y.1.re)*(x.1.re + -y.1.re) +
          (x.1.im + -y.1.im)*(x.1.im + -y.1.im) + w*w = r := by
  letI := Cplx.field fix
  intro P eq x y r sq h
  rcases h with rfl|⟨d,a,v,b,sub,na,nb,add⟩
  · obtain ⟨t,prod⟩ := sq
    exact ⟨t,Eq.trans (by fring) prod⟩
  have norm {u z : Pt (Cplx F)} (g : Flow.SquareNorm P pe u z) :
      z.1.re = Cplx.norm u.1 :=
    congrArg Cplx.re ((Escape.ball_norm_formula eq g).trans (Cplx.norm_eq u.1))
  have diff : x.1 = y.1 + d.1 := Escape.ball_add eq sub
  have re : x.1.re = y.1.re + d.1.re := congrArg Cplx.re diff
  have im : x.1.im = y.1.im + d.1.im := congrArg Cplx.im diff
  have sum : r = a.1.re + b.1.re := congrArg Cplx.re (Escape.ball_add eq add)
  obtain ⟨t,prod⟩ := Cplx.norm_as_square fix v.1
  refine ⟨t,?_⟩
  rw [re,im,sum,norm na,norm nb,prod]
  fring [Cplx.norm]

/- A nonzero square d has square reciprocal since 1/d=d(1/d)². -/
theorem square_reciprocal {d : F} (sq : Square d) (nz : d ≠ 𝟘) :
    Square (Fld.inv d) := by
  have h := sq_mul sq (show Square (Fld.inv d * Fld.inv d) from ⟨_,rfl⟩)
  rw [← mulA,mulI nz,one_mul] at h
  exact h

theorem meeting_square (fix : ∀ x : F, x†=x) :
    letI := Cplx.field fix
    ∀ {P : Pt (Cplx F) → Pt (Cplx F) → Prop}, Equivalent Q P →
    ∀ {U : Pt (Cplx F) → Pt (Cplx F) → Prop} {x : Pt (Cplx F)},
      Intersects P pe U x → ∀ (n : Nat) (u : F),
      U (Cplx.ofReal (count F n),𝟘) (Cplx.ofReal u,𝟘) →
      ∃ a : F, (x.1.re + -u)*(x.1.re + -u) + (x.1.im*x.1.im) + a*a =
        (𝟙+𝟙+𝟙+𝟙) * Fld.inv (count F (n+1)) := by
  letI := Cplx.field fix
  intro P eq U x hit n u sample
  have d := model_tests (Cplx F)
  have m := twin_mobile (move_tests d eq) (gap_twin d eq (model_twin (Cplx F)))
  have mn := mark_count fix eq n
  obtain ⟨r,v,rad,h,k⟩ := hit _ mn _ sample
  obtain rfl := radius_unique m mn rad (draw_radius fix n P eq)
  have sq := square_reciprocal (sq_count fix (n+1)) (count_ne fix n)
  obtain ⟨a,ha⟩ := meet_gap fix eq sq h
  obtain ⟨b,hb⟩ := meet_gap fix eq sq k
  have t := Escape.two_step u 𝟘 v.1.re v.1.im x.1.re x.1.im a b _ ha hb
  rw [neg_zero,add0] at t
  have four (p q s w : F) : Square (p*p + q*q + s*s + w*w) :=
    sq_add fix (sq_add fix (sq_add fix ⟨_,rfl⟩ ⟨_,rfl⟩) ⟨_,rfl⟩) ⟨_,rfl⟩
  obtain ⟨y,val⟩ := four (u + x.1.re + -(v.1.re+v.1.re))
    (𝟘 + x.1.im + -(v.1.im+v.1.im)) (a+b) (a + -b)
  exact ⟨y,by rw [val]; exact t⟩

#print axioms mark_count
#print axioms meeting_unit
#print axioms meet_gap
#print axioms square_reciprocal
#print axioms meeting_square
end Mesh
end Concise.FieldModel
