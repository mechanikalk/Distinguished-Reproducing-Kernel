import NativePolarChords

/-! Recover point addition before choosing either mark. Independent points
complete a parallelogram. For two points on one radial an auxiliary
direction moves the construction off the radial and then back. -/
set_option genInjectivity false
set_option maxHeartbeats 2500000
namespace Concise.NativeIncidenceDiagram
open NativeSelection (Vec vec vec_ext zeroVec)
open NativeCompletedScalarAlgebra (Scalar mul_eq_zero_iff)
open NativeIncidencePlane (ChartMap AddPoint Origin Radial radial_iff origin_iff)
open NativeRelationSelection (orthogonal)
open NativeShear (add)
variable {X Y : Type} {Q : X → X → Prop} {R : Y → Y → Prop}

def Parallelogram (Q : X → X → Prop) (x y z : X) :=
  ¬ Radial Q x y ∧ Parallel Q x y z ∧ Parallel Q y x z

def Translate (Q : X → X → Prop) (x y z : X) :=
  (Origin Q x ∧ z=y) ∨ (Origin Q y ∧ z=x) ∨ Parallelogram Q x y z ∨
    ∃ d t s, Parallelogram Q x d t ∧ Parallelogram Q t y s ∧
      Parallel Q x y z ∧ Parallel Q d z s

theorem Relabel.parallelogram (l : Relabel Q R) (x y z : X) :
    Parallelogram Q x y z ↔ Parallelogram R (l.send x) (l.send y) (l.send z) :=
  and_congr (not_congr (l.radial x y)) (and_congr (l.parallel x y z) (l.parallel y x z))

theorem Relabel.translate (l : Relabel Q R) (x y z : X) :
    Translate Q x y z ↔ Translate R (l.send x) (l.send y) (l.send z) := by
  refine or_congr (and_congr (l.origin x) ⟨congrArg l.send,l.inj⟩) (or_congr
    (and_congr (l.origin y) ⟨congrArg l.send,l.inj⟩) (or_congr (l.parallelogram x y z) ?_))
  constructor
  · rintro ⟨d,t,s,ht,hs,hx,hd⟩
    exact ⟨_,_,_,(l.parallelogram _ _ _).mp ht,(l.parallelogram _ _ _).mp hs,
      (l.parallel _ _ _).mp hx,(l.parallel _ _ _).mp hd⟩
  · rintro ⟨d,t,s,ht,hs,hx,hd⟩
    obtain ⟨d,rfl⟩ := l.onto d
    obtain ⟨t,rfl⟩ := l.onto t
    obtain ⟨s,rfl⟩ := l.onto s
    exact ⟨_,_,_,(l.parallelogram _ _ _).mpr ht,(l.parallelogram _ _ _).mpr hs,
      (l.parallel _ _ _).mpr hx,(l.parallel _ _ _).mpr hd⟩

private theorem directions {x d : Vec 2} (h : ¬ Radial orthogonal x d) :
    x≠zeroVec 2 ∧ d≠zeroVec 2 := by
  rw [radial_iff] at h
  constructor <;> rintro rfl <;> unfold zeroVec at h <;> grind only

private theorem crossing {x d y z s : Vec 2} (h : ¬ Radial orthogonal x d)
    (hx : Parallel orthogonal x y z) (hd : Parallel orthogonal d z s)
    (hs : s 0*d 1-s 1*d 0=(x 0+y 0)*d 1-(x 1+y 1)*d 0) :
    z=add x y := by
  rw [parallel_iff _ _ _ (directions h).1] at hx
  rw [parallel_iff _ _ _ (directions h).2] at hd
  rw [radial_iff] at h
  have hn : x 0*d 1-x 1*d 0≠0 := by grind only
  have agree (i : Fin 2) (hi : i=0 ∨ i=1) : z i=add x y i := by
    have he : (x 0*d 1-x 1*d 0)*(z i-(x i+y i))=0 := by
      rcases hi with rfl|rfl <;> grind only
    have hz := ((mul_eq_zero_iff _ _).mp he).resolve_left hn
    unfold add
    grind only
  exact vec_ext _ _ (agree 0 (.inl rfl)) (agree 1 (.inr rfl))

theorem parallelogram_iff (x y z : Vec 2) :
    Parallelogram orthogonal x y z ↔ ¬ Radial orthogonal x y ∧ z=add x y := by
  constructor
  · rintro ⟨h,hx,hy⟩
    exact ⟨h,crossing h hx (fun k hk => (hy k hk).symm) (by grind only)⟩
  · rintro ⟨h,rfl⟩
    refine ⟨h,(parallel_iff _ _ _ (directions h).1).mpr ?_,
      (parallel_iff _ _ _ (directions h).2).mpr ?_⟩ <;> unfold add <;> grind only

private theorem auxiliary (x y : Vec 2) (hx : x≠zeroVec 2) (hy : y≠zeroVec 2)
    (h : Radial orthogonal x y) :
    ∃ d, ¬ Radial orthogonal x d ∧ ¬ Radial orthogonal (add x d) y := by
  rw [radial_iff] at h
  by_cases ha : x 0=0
  · have hb : x 1≠0 := fun he => hx (vec_ext _ _ ha he)
    have hc : y 0=0 := ((mul_eq_zero_iff (x 1) _).mp (by grind only)).resolve_left hb
    have hd : y 1≠0 := fun he => hy (vec_ext _ _ hc he)
    refine ⟨vec 1 0,?_⟩
    rw [radial_iff,radial_iff]
    change x 0*0≠x 1*1 ∧ (x 0+1)*y 1≠(x 1+0)*y 0
    constructor <;> grind only
  · have hc : y 0≠0 := by
      intro he
      have hd := ((mul_eq_zero_iff (x 0) (y 1)).mp (by grind only)).resolve_left ha
      exact hy (vec_ext _ _ he hd)
    refine ⟨vec 0 1,?_⟩
    rw [radial_iff,radial_iff]
    change x 0*1≠x 1*0 ∧ (x 0+0)*y 1≠(x 1+1)*y 0
    constructor <;> grind only

private theorem polar_origin (x : Vec 2) : Origin orthogonal x ↔ x=zeroVec 2 := by
  rw [origin_iff,show vec 0 0=zeroVec 2 from vec_ext _ _ rfl rfl]

private theorem add_origin (x : Vec 2) : add x (zeroVec 2)=x ∧ add (zeroVec 2) x=x := by
  constructor <;> funext i <;> unfold add zeroVec <;> grind only

theorem translate_iff (x y z : Vec 2) : Translate orthogonal x y z ↔ z=add x y := by
  constructor
  · rintro (⟨hx,rfl⟩|⟨hy,rfl⟩|h|⟨d,t,s,ht,hs,hx,hd⟩)
    · rw [(polar_origin _).mp hx,(add_origin y).2]
    · rw [(polar_origin _).mp hy,(add_origin x).1]
    · exact ((parallelogram_iff _ _ _).mp h).2
    · obtain ⟨h,rfl⟩ := (parallelogram_iff _ _ _).mp ht
      obtain ⟨_,rfl⟩ := (parallelogram_iff _ _ _).mp hs
      exact crossing h hx hd (by unfold add; grind only)
  · rintro rfl
    by_cases hx : x=zeroVec 2
    · exact .inl ⟨(polar_origin _).mpr hx,by rw [hx,(add_origin y).2]⟩
    by_cases hy : y=zeroVec 2
    · exact .inr (.inl ⟨(polar_origin _).mpr hy,by rw [hy,(add_origin x).1]⟩)
    right
    right
    by_cases h : Radial orthogonal x y
    · obtain ⟨d,h₁,h₂⟩ := auxiliary x y hx hy h
      refine .inr ⟨d,_,_,(parallelogram_iff _ _ _).mpr ⟨h₁,rfl⟩,
        (parallelogram_iff _ _ _).mpr ⟨h₂,rfl⟩,(parallel_iff _ _ _ hx).mpr ?_,
        (parallel_iff _ _ _ (directions h₁).2).mpr ?_⟩ <;> unfold add <;> grind only
    · exact .inl ((parallelogram_iff _ _ _).mpr ⟨h,rfl⟩)

theorem chart_translate (C : ChartMap Q) (x y z : X) :
    Translate Q x y z ↔ AddPoint Q C.E C.F x y z := by
  let l : Relabel (@orthogonal 2) Q :=
    ⟨C.atPoint,C.inj,fun u => by
      obtain ⟨p,q,rfl⟩ := C.exists_xy u
      exact ⟨vec p q,rfl⟩,fun _ _ => (C.incidence _ _).symm⟩
  obtain ⟨a,b,rfl⟩ := C.exists_xy x
  obtain ⟨c,d,rfl⟩ := C.exists_xy y
  obtain ⟨p,q,rfl⟩ := C.exists_xy z
  rw [C.addPoint]
  change Translate Q (l.send (vec a b)) (l.send (vec c d)) (l.send (vec p q)) ↔ _
  rw [← l.translate,translate_iff]
  have he : add (vec a b) (vec c d)=vec (a+c) (b+d) := vec_ext _ _ rfl rfl
  rw [he]
  exact ⟨congrArg l.send,l.inj⟩

theorem framed_translate (l : Relabel (@orthogonal 2) Q) {e f : X} (h : Frame Q e f)
    (x y z : X) : Translate Q x y z ↔ AddPoint Q e f x y z := by
  obtain ⟨C,rfl,rfl⟩ := chart_of_frame l h
  exact chart_translate C x y z

#print axioms Translate
#print axioms Relabel.translate
#print axioms translate_iff
#print axioms chart_translate
#print axioms framed_translate
end Concise.NativeIncidenceDiagram
