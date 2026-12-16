# Inventory of the 28 new propositions

Each statement is quoted from the source with the file's implicit variables and namespace openings. The two field-model files are listed last. Each proof has a corresponding axiom query and is included in the combined kernel replay.

## [OrbitRiseRatio](OrbitRiseRatio.lean)

### ratio_at

```lean
theorem ratio_at (p : Spine Q e f o) (ab : Abelian Q e f) (xy : Adjoint Q e f x y)
    (ne : x≠y) (real : Adjoint Q e f t t) :
    ∃ u v c, Plus Q e f t x u ∧ Plus Q e f t y v ∧ Times Q e f c v u ∧
      UnitFactor Q e f c ∧ c≠e
```

### ratio_injective

```lean
theorem ratio_injective (p : Spine Q e f o) (ne : c≠e)
    (tx : Plus Q e f t x u) (ty : Plus Q e f t y v) (cv : Times Q e f c v u)
    (sx : Plus Q e f a x u') (sy : Plus Q e f a y v') (cv' : Times Q e f c v' u') :
    t=a
```

### detect

```lean
theorem detect (r : ReturnsAt K e f o) (nr : ¬ Radial (Links K) e x)
    (h : TurnSecond (Links K) e f b x u) (g : TurnSecond (Links K) e f c x v)
    (same : SameRow (Links K) u v) : b=c
```

### row_dec

```lean
theorem row_dec (p : Spine Q e f o) (x y : X) : SameRow Q x y ∨ ¬ SameRow Q x y
```

## [OrbitRiseThermal](OrbitRiseThermal.lean)

### escape

```lean
theorem escape (p : Spine Q e f o) (R : Nat → X → Prop)
    (all : ∀ n, ∃ z, R n z)
    (apart : ∀ n l, n<l → ∀ z w, R n z → R l w → ¬ SameRow Q z w)
    (fs : Release.Batch S) (N : Nat) :
    ∃ n z, N ≤ n ∧ R n z ∧ ∀ t, S t → ¬ SameRow Q z t
```

### shift

```lean
theorem shift (r : ReturnsAt K e f o) (n : Nat) :
    ∃ w t, Growth.Stage K n w ∧ K w w t ∧ Growth.Stage K (n+1) t ∧
      ¬ Growth.Stage K n t ∧ Adjoint (Links K) e f t t
```

### thermal_escape

```lean
theorem thermal_escape (r : ReturnsAt K e f o) (ad : Adjoint (Links K) e f x y)
    (ne : x≠y) (nr : ¬ Radial (Links K) e a) (fs : Release.Batch S) (N : Nat) :
    ∃ n w t u v c z, N ≤ n ∧ Growth.Stage K n w ∧ K w w t ∧
      Growth.Stage K (n+1) t ∧ ¬ Growth.Stage K n t ∧
      Temperature.Vanishes K e f t ∧
      (∀ m, NativeIncidencePlane.Numeral (Links K) e f N m → ¬ History.Visible K e f m t) ∧
      Plus (Links K) e f t x u ∧ Plus (Links K) e f t y v ∧ Times (Links K) e f c v u ∧
      UnitFactor (Links K) e f c ∧ c≠e ∧
      Corresponds (TurnSecond (Links K) e f c) K K ∧ Transport K (TurnSecond (Links K) e f c) ∧
      TurnSecond (Links K) e f c a z ∧ ∀ j, S j → ¬ SameRow (Links K) z j
```

## [OrbitRiseRows](OrbitRiseRows.lean)

### third

```lean
theorem third (r : ReturnsAt K e f o) (g : Corresponds D K K)
    (fy : D f y) (edge : Links K y f) (m : Corresponds M K K)
    (fx : M f x) (fresh : ¬ SameRow (Links K) x f) (other : ¬ SameRow (Links K) x y) :
    ∃ b u, Adjoint (Links K) e f b u ∧ b≠u
```

### two_only

```lean
theorem two_only (r : ReturnsAt K e f o)
    (fixed : ¬ ∃ b u, Adjoint (Links K) e f b u ∧ b≠u) :
    ∃ D y, Corresponds D K K ∧ Transport K D ∧ D f y ∧ Links K y f ∧
      ¬ SameRow (Links K) y f ∧ ∀ M x, Corresponds M K K → M f x →
        SameRow (Links K) x f ∨ SameRow (Links K) x y
```

### grows_iff

```lean
theorem grows_iff (r : ReturnsAt K e f o) :
    (∀ S : X → Prop, Release.Batch S → ∃ M x, Corresponds M K K ∧ Transport K M ∧
       M f x ∧ ∀ w, S w → ¬ SameRow (Links K) x w) ↔
    ∃ b u, Adjoint (Links K) e f b u ∧ b≠u
```

### point_iff

```lean
theorem point_iff (r : ReturnsAt K e f o) (ad : Adjoint (Links K) e f x y) (ne : x≠y) :
    (∀ S : X → Prop, Release.Batch S → ∃ M z, Corresponds M K K ∧ Transport K M ∧
       M a z ∧ ∀ w, S w → ¬ SameRow (Links K) z w) ↔ ¬ Radial (Links K) e a
```

### third_iff

```lean
theorem third_iff (r : ReturnsAt K e f o) (g : Corresponds D K K)
    (fy : D f y) (edge : Links K y f) :
    (∃ M x, Corresponds M K K ∧ M f x ∧ ¬ SameRow (Links K) x f ∧ ¬ SameRow (Links K) x y) ↔
    (∀ S : X → Prop, Release.Batch S → ∃ M x, Corresponds M K K ∧ Transport K M ∧
       M f x ∧ ∀ w, S w → ¬ SameRow (Links K) x w)
```

## [OrbitRiseSkew](OrbitRiseSkew.lean)

### skew_test

```lean
theorem skew_test (r : ReturnsAt K e f o) (i : X) :
    let Q := Links K
    let A := TurnExchange Q e f i
    (∃ j, Adjoint Q e f i j ∧ Plus Q e f i j o) ↔
      (∀ x, ∃ y, A x y) ∧
      ∀ a b c d u v, A a b → A c d →
        Projective.pairing Q e b c u → Projective.pairing Q e a d v → Plus Q e f u v o
```

### pair_iff

```lean
theorem pair_iff (r : ReturnsAt K e f o) :
    let Q := Links K
    let T := TurnExchange Q e f
    (∀ S : X → Prop, Release.Batch S → ∃ M x, Corresponds M K K ∧ Transport K M ∧
       M f x ∧ ∀ w, S w → ¬ SameRow Q x w) ↔
    (∀ a, ∃ b, T e a b) ∧
    (∀ a b c d u, T e a b → T e c d →
      (Projective.pairing Q e b c u ↔ Projective.pairing Q e a d u)) ∧
    ∃ i, ¬ Origin Q i ∧ (∀ a, ∃ b, T i a b) ∧
      ∀ a b c d u v, T i a b → T i c d →
        Projective.pairing Q e b c u → Projective.pairing Q e a d v → Plus Q e f u v o
```

### one_norm

```lean
theorem one_norm (r : ReturnsAt K e f o) (ni : ¬ Origin (Links K) i)
    (h : ∀ a, ∃ b, TurnExchange (Links K) e f i a b)
    (sk : ∀ a b c d u v, TurnExchange (Links K) e f i a b → TurnExchange (Links K) e f i c d →
      Projective.pairing (Links K) e b c u → Projective.pairing (Links K) e a d v →
      Plus (Links K) e f u v o) :
    let Q := Links K
    let T := TurnExchange Q e f
    ∃ d k, Projective.pairing Q e i i d ∧ ¬ Origin Q d ∧ Plus Q e f k d o ∧
      (∀ a c, (∃ b, T i a b ∧ T i b c) ↔ ProjectiveScale Q e k a c) ∧
      ((∃ t, Adjoint Q e f t t ∧ Times Q e f t t d) ↔
        ∃ u v, Cycle.OrthogonalOutputs K u v)
```

## [OrbitRiseCycle](OrbitRiseCycle.lean)

### skew_square

```lean
theorem skew_square (p : Spine Q e f o) (ij : Adjoint Q e f i j)
    (s : Plus Q e f i j o) (sq : Times Q e f i i k) (kk : Times Q e f k k e) :
    Times Q e f i j e
```

### cycle_iff

```lean
theorem cycle_iff (r : ReturnsAt K e f o) (i : X) :
    let Q := Links K
    let A := TurnExchange Q e f i
    ((∃ b c d, A e b ∧ A b c ∧ A c d ∧ A d e) ∧
      ∀ a b c d u v, A a b → A c d → Projective.pairing Q e b c u →
        Projective.pairing Q e a d v → Plus Q e f u v o) ↔
    ∃ j, Cycle.OrthogonalOutputs K i j
```

### cycle_global

```lean
theorem cycle_global (r : ReturnsAt K e f o) (i : X) :
    let Q := Links K
    let A := TurnExchange Q e f i
    (∃ b c d, A e b ∧ A b c ∧ A c d ∧ A d e) →
    (∀ a b c d u v, A a b → A c d → Projective.pairing Q e b c u →
      Projective.pairing Q e a d v → Plus Q e f u v o) →
    (∀ a, ∃ b, A a b) ∧
    (∀ a b c d u, A a b → A c d → (K a c u ↔ K b d u)) ∧
    (∀ a z, (∃ b, A a b ∧ A b z) ↔ IntrinsicSum Q a z o) ∧
    (∀ a z, (∃ b c d, A a b ∧ A b c ∧ A c d ∧ A d z) ↔ SameRow Q a z) ∧
    ∀ S : X → Prop, Release.Batch S → ∃ M x, Corresponds M K K ∧ Transport K M ∧
       M f x ∧ ∀ w, S w → ¬ SameRow Q x w
```

### split_iff

```lean
theorem split_iff (r : ReturnsAt K e f o) :
    (∀ S : X → Prop, Release.Batch S → (∃ y, S y) →
      (∀ y, S y → ∃ D, Corresponds D K K ∧ Transport K D ∧ D f y) →
      ∃ M x y, Corresponds M K K ∧ Transport K M ∧ M f x ∧ M x y ∧ S y ∧
        ∀ w, S w → ¬ SameRow (Links K) x w) ↔
    FixedRoots (Links K) e f ∧
    (∀ S : X → Prop, Release.Batch S → ∃ M x, Corresponds M K K ∧ Transport K M ∧
       M f x ∧ ∀ w, S w → ¬ SameRow (Links K) x w)
```

## [OrbitRiseDual](OrbitRiseDual.lean)

### mixed_probe

```lean
theorem mixed_probe (d : Pt F → Pt F) :
    (∀ v, (compact (d v) (boost pe (𝟘,pe))).2 = (boost v (compact (d pe) (𝟘,pe))).2) ↔
    ∃ c : F, c† = -c ∧ ∀ v, d v = sm c v
```

### pole_test

```lean
theorem pole_test {c : F} (sk : c† = -c) :
    let C := compact (sm c pe)
    (C (C (C (C (𝟙,po))))).1 = 𝟙 ↔ c*c = -𝟙
```

### dual_iff

```lean
theorem dual_iff (d : Pt F → Pt F) :
    let C := compact (d pe)
    ((∀ v, (compact (d v) (boost pe (𝟘,pe))).2 = (boost v (C (𝟘,pe))).2) ∧
      (C (C (C (C (𝟙,po))))).1 = 𝟙) ↔ CycleForms.Compatible d
```

### dual_operators

```lean
theorem dual_operators (d : Pt F → Pt F)
    (mixed : ∀ v, (compact (d v) (boost pe (𝟘,pe))).2 = (boost v (compact (d pe) (𝟘,pe))).2)
    (path : let C := compact (d pe); (C (C (C (C (𝟙,po))))).1 = 𝟙) :
    (∀ (v : Pt F) x y, hh (boost v x) y = hh x (boost v y)) ∧
    (∀ (v : Pt F) x y, hh (compact (d v) x) y = -hh x (compact (d v) y)) ∧
    (∀ (v : Pt F) x y, hhMinus (boost v x) y = -hhMinus x (boost v y)) ∧
    (∀ (v : Pt F) x y, hhMinus (compact (d v) x) y = hhMinus x (compact (d v) y)) ∧
    (∀ v w, compactPoint (d v) (d w) = compactPoint v w) ∧
    (∀ u v w z x, compact (d u) (compact (d v) (compact (d w) (compact (d z) x))) =
      boost u (boost v (boost w (boost z x)))) ∧
    ∃ J : P3 F → P3 F, (∀ x, J (J x) = act (-𝟙) x) ∧
      (∀ v x, J (boost v x) = boost v (J x)) ∧
      (∀ v x, compact (d v) x = J (boost v x)) ∧ ∀ x y, hh (J x) y = -hh x (J y)
```

## [OrbitRiseModels](OrbitRiseModels.lean)

### mixed_iff

```lean
theorem mixed_iff (F : Type) [Fld F] {e f o : Pt F}
    (r : ReturnsAt (Entries (compactPoint (F:=F))) e f o) :
    let K := Entries (compactPoint (F:=F))
    (∀ S : Pt F → Prop, Release.Batch S → ∃ M x, Corresponds M K K ∧ Transport K M ∧
       M f x ∧ ∀ w, S w → ¬ SameRow (Links K) x w) ↔
    ∃ d : Pt F → Pt F, d pe ≠ po ∧
      ∀ v, (compact (d v) (boost pe (𝟘,pe))).2 = (boost v (compact (d pe) (𝟘,pe))).2
```

### selection_iff

```lean
theorem selection_iff (F : Type) [Fld F] {e f o : Pt F}
    (r : ReturnsAt (Entries (compactPoint (F:=F))) e f o) :
    let K := Entries (compactPoint (F:=F))
    ComplexOverFixed F ↔ Boosts F ∧
    (∀ S : Pt F → Prop, Release.Batch S → ∃ M x, Corresponds M K K ∧ Transport K M ∧
       M f x ∧ ∀ w, S w → ¬ SameRow (Links K) x w)
```

### real_rows

```lean
theorem real_rows :
    let K := Entries (compactPoint (F:=Euclid.Line))
    ∀ e f o, ReturnsAt K e f o →
    ∃ D y, Corresponds D K K ∧ Transport K D ∧ D f y ∧ Links K y f ∧
      ¬ SameRow (Links K) y f ∧ ∀ M x, Corresponds M K K → M f x →
        SameRow (Links K) x f ∨ SameRow (Links K) x y
```

### unbounded_without_cycle

```lean
theorem unbounded_without_cycle :
    ∃ (D : Type) (_ : Fld D),
      let K := Entries (compactPoint (F:=D))
      Separation D ∧ Range.Unique K ∧ (∀ x, Range.Generated K x) ∧
      Expands K K ∧ History.Continues K pe pf po ∧
      (∀ S : Pt D → Prop, Release.Batch S →
        ∃ n, ∀ j, n ≤ j → ∀ A : Nat → Pt D → Prop, (∃ a, A 0 a) →
        (∀ k a b, A k a → K a a b → A (k+1) b) →
        ∃ m, A (j+2) m ∧ ∀ x, S x → ∃ w u, Weight K pe pf x 2 w ∧
          NativeIncidencePlane.Times (Links K) pe pf m w u ∧ NormBelow (Links K) pe pf pe u) ∧
      (∀ e f o, ReturnsAt K e f o →
        ∀ S : Pt D → Prop, Release.Batch S → ∃ M x, Corresponds M K K ∧ Transport K M ∧
          M f x ∧ ∀ w, S w → ¬ SameRow (Links K) x w) ∧
      (¬ ∃ d : Pt D → Pt D, (∀ v, (compact (d v) (boost pe (𝟘,pe))).2 =
        (boost v (compact (d pe) (𝟘,pe))).2) ∧
        (let C := compact (d pe); (C (C (C (C (𝟙,po))))).1 = 𝟙)) ∧
      ¬ Boosts D
```

### complex_both

```lean
theorem complex_both :
    let K := Entries (compactPoint (F:=Euclid.Complex))
    Boosts Euclid.Complex ∧
    (∀ S : Pt Euclid.Complex → Prop, Release.Batch S → ∃ M x, Corresponds M K K ∧ Transport K M ∧
       M pf x ∧ ∀ w, S w → ¬ SameRow (Links K) x w) ∧
    ∃ d : Pt Euclid.Complex → Pt Euclid.Complex,
      (∀ v, (compact (d v) (boost pe (𝟘,pe))).2 = (boost v (compact (d pe) (𝟘,pe))).2) ∧
      (let C := compact (d pe); (C (C (C (C (𝟙,po))))).1 = 𝟙)
```
