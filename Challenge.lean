module

public import Mathlib.RingTheory.RegularLocalRing.Polynomial

@[expose] public section

namespace Mathoverflow50236

universe u

/-- Degree transport along an equality `m = n` in a `ℤ`-graded family `P`. -/
def castPart {P : ℤ → Type u} {m n : ℤ} (h : m = n) (x : P m) : P n :=
  Eq.rec (motive := fun k _ => P k) x h

/-- `S`-linear degree transport along `m = n` in a `ℤ`-graded family of `S`-modules. -/
def castLinear (S : Type u) [CommRing S] (P : ℤ → Type u) [∀ n, AddCommGroup (P n)]
    [∀ n, Module S (P n)] {m n : ℤ} (h : m = n) : P m →ₗ[S] P n :=
  Eq.rec (motive := fun k _ => P m →ₗ[S] P k) LinearMap.id h

/-- Koszul sign `(-1)^i ∈ ℤ` attached to a cohomological degree `i : ℤ`. -/
def koszulSign (i : ℤ) : ℤ :=
  (-1 : ℤ) ^ i.natAbs

/-- A cohomological differential graded `S`-algebra `A = ⨁_{n ∈ ℤ} A^n` with degree-`+1`
differential `d n : A^n →ₗ[S] A^{n+1}` satisfying `d² = 0`, `d(1) = 0`, unital associativity,
and the graded Leibniz rule `d(a b) = d(a) b + (-1)^{|a|} a d(b)`. -/
structure DGAlgebra (S : Type u) [CommRing S] : Type (u + 1) where
  /-- Degree-`n` homogeneous component `A^n`. -/
  part : ℤ → Type u
  /-- Additive commutative group structure on `A^n`. -/
  instAddCommGroup : ∀ n : ℤ, AddCommGroup (part n)
  /-- `S`-module structure on `A^n`. -/
  instModule : ∀ n : ℤ, Module S (part n)
  /-- Cohomological differential `d^n : A^n →ₗ[S] A^{n+1}`. -/
  d : ∀ n : ℤ, part n →ₗ[S] part (n + 1)
  /-- Cochain condition `d^{n+1} ∘ d^n = 0`. -/
  d_sq : ∀ (n : ℤ) (a : part n), d (n + 1) (d n a) = 0
  /-- Multiplicative identity `1 ∈ A^0`. -/
  one : part 0
  /-- The identity element is a degree-`0` cocycle. -/
  d_one : d 0 one = 0
  /-- `S`-bilinear graded multiplication `A^i × A^j → A^{i+j}`. -/
  mul : ∀ {i j : ℤ}, part i →ₗ[S] part j →ₗ[S] part (i + j)
  /-- Left unit law `1 · a = a`. -/
  one_mul : ∀ {n : ℤ} (a : part n), castPart (zero_add n) (mul one a) = a
  /-- Right unit law `a · 1 = a`. -/
  mul_one : ∀ {n : ℤ} (a : part n), castPart (add_zero n) (mul a one) = a
  /-- Graded associativity `(a · b) · c = a · (b · c)`. -/
  mul_assoc : ∀ {i j k : ℤ} (a : part i) (b : part j) (c : part k),
    castPart (add_assoc i j k) (mul (mul a b) c) = mul a (mul b c)
  /-- Graded Leibniz rule `d(a · b) = d(a) · b + (-1)^{|a|} a · d(b)`. -/
  leibniz : ∀ {i j : ℤ} (a : part i) (b : part j),
    d (i + j) (mul a b) =
      castPart (add_right_comm i 1 j) (mul (d i a) b) +
        koszulSign i • castPart (add_assoc i j 1).symm (mul a (d j b))

/-- Additive commutative group instance on the degree-`n` component `A.part n`. -/
instance instAddCommGroupDGAlgPart {S : Type u} [CommRing S] (A : DGAlgebra S) (n : ℤ) :
    AddCommGroup (A.part n) :=
  A.instAddCommGroup n

/-- `S`-module instance on the degree-`n` component `A.part n`. -/
instance instModuleDGAlgPart {S : Type u} [CommRing S] (A : DGAlgebra S) (n : ℤ) :
    Module S (A.part n) :=
  A.instModule n

/-- Strict graded-commutativity of a cohomological dg-`S`-algebra `A`: `b · a = (-1)^{|a||b|} a · b`
for all homogeneous `a, b`, and `a · a = 0` for every homogeneous element `a` of odd degree. -/
def DGAlgebra.IsGradedCommutative {S : Type u} [CommRing S] (A : DGAlgebra S) : Prop :=
  (∀ {i j : ℤ} (a : A.part i) (b : A.part j),
    A.mul b a = ((-1 : ℤ) ^ (i.natAbs * j.natAbs)) • castPart (add_comm i j) (A.mul a b)) ∧
  (∀ {i : ℤ}, Odd i → ∀ a : A.part i, A.mul a a = 0)

/-- Un-signed (ordinary) commutativity `b · a = a · b` across all homogeneous components. -/
def DGAlgebra.IsStrictlyCommutative {S : Type u} [CommRing S] (A : DGAlgebra S) : Prop :=
  ∀ {i j : ℤ} (a : A.part i) (b : A.part j),
    A.mul b a = castPart (add_comm i j) (A.mul a b)

/-- A dg-`S`-algebra `A` is supported in the degree interval `[lo, hi]`. -/
def DGAlgebra.SupportedIn {S : Type u} [CommRing S] (A : DGAlgebra S) (lo hi : ℤ) : Prop :=
  ∀ n : ℤ, (n < lo ∨ hi < n) → Subsingleton (A.part n)

/-- A dg-`S`-algebra `A` is bounded if `A^n = 0` outside some finite interval `[lo, hi]`. -/
def DGAlgebra.IsBounded {S : Type u} [CommRing S] (A : DGAlgebra S) : Prop :=
  ∃ lo hi : ℤ, A.SupportedIn lo hi

/-- A dg-`S`-algebra `A` is degreewise `S`-free if `A^n` is a free `S`-module for every `n : ℤ`. -/
def DGAlgebra.IsDegreewiseFree {S : Type u} [CommRing S] (A : DGAlgebra S) : Prop :=
  ∀ n : ℤ, Module.Free S (A.part n)

/-- A dg-`S`-algebra `A` is degreewise finitely generated `S`-free. -/
def DGAlgebra.IsDegreewiseFiniteFree {S : Type u} [CommRing S] (A : DGAlgebra S) : Prop :=
  ∀ n : ℤ, Module.Free S (A.part n) ∧ Module.Finite S (A.part n)

/-- Connectivity in degree zero: the unit map `s ↦ s • 1` is surjective `S → A^0`. -/
def DGAlgebra.HasScalarDegreeZero {S : Type u} [CommRing S] (A : DGAlgebra S) : Prop :=
  ∀ a : A.part 0, ∃ s : S, s • A.one = a

/-- A left cohomological differential graded module `M = ⨁_{n ∈ ℤ} M^n` over `A : DGAlgebra S`,
with degree-`+1` differential `d n : M^n →ₗ[S] M^{n+1}` satisfying `d² = 0`, unital and
associative graded `A`-action, and `d(a · m) = d_A(a) · m + (-1)^{|a|} a · d(m)`. -/
structure DGModule {S : Type u} [CommRing S] (A : DGAlgebra S) : Type (u + 1) where
  /-- Degree-`n` homogeneous component `M^n`. -/
  part : ℤ → Type u
  /-- Additive commutative group structure on `M^n`. -/
  instAddCommGroup : ∀ n : ℤ, AddCommGroup (part n)
  /-- `S`-module structure on `M^n`. -/
  instModule : ∀ n : ℤ, Module S (part n)
  /-- Cohomological differential `d^n : M^n →ₗ[S] M^{n+1}`. -/
  d : ∀ n : ℤ, part n →ₗ[S] part (n + 1)
  /-- Cochain condition `d^{n+1} ∘ d^n = 0`. -/
  d_sq : ∀ (n : ℤ) (m : part n), d (n + 1) (d n m) = 0
  /-- `S`-bilinear graded action `A^i × M^j → M^{i+j}`. -/
  act : ∀ {i j : ℤ}, A.part i →ₗ[S] part j →ₗ[S] part (i + j)
  /-- Unitality `1 · m = m`. -/
  one_act : ∀ {n : ℤ} (m : part n), castPart (zero_add n) (act A.one m) = m
  /-- Associativity `(a · b) · m = a · (b · m)`. -/
  mul_act : ∀ {i j k : ℤ} (a : A.part i) (b : A.part j) (m : part k),
    act (A.mul a b) m = castPart (add_assoc i j k).symm (act a (act b m))
  /-- Graded Leibniz rule `d(a · m) = d_A(a) · m + (-1)^{|a|} a · d(m)`. -/
  leibniz : ∀ {i j : ℤ} (a : A.part i) (m : part j),
    d (i + j) (act a m) =
      castPart (add_right_comm i 1 j) (act (A.d i a) m) +
        koszulSign i • castPart (add_assoc i j 1).symm (act a (d j m))

/-- Additive commutative group instance on the degree-`n` component `M.part n`. -/
instance instAddCommGroupDGModPart {S : Type u} [CommRing S] {A : DGAlgebra S}
    (M : DGModule A) (n : ℤ) : AddCommGroup (M.part n) :=
  M.instAddCommGroup n

/-- `S`-module instance on the degree-`n` component `M.part n`. -/
instance instModuleDGModPart {S : Type u} [CommRing S] {A : DGAlgebra S}
    (M : DGModule A) (n : ℤ) : Module S (M.part n) :=
  M.instModule n

/-- Degree-`n` cocycle submodule `Z^n(M) = ker(d^n : M^n → M^{n+1})`. -/
def DGModule.cocycles {S : Type u} [CommRing S] {A : DGAlgebra S} (M : DGModule A) (n : ℤ) :
    Submodule S (M.part n) :=
  LinearMap.ker (M.d n)

/-- Degree-`n` coboundary map `M^{n-1} →ₗ[S] M^n` obtained from `d^{n-1}` via `(n - 1) + 1 = n`. -/
def DGModule.prevDiff {S : Type u} [CommRing S] {A : DGAlgebra S} (M : DGModule A) (n : ℤ) :
    M.part (n - 1) →ₗ[S] M.part n :=
  (castLinear S M.part (sub_add_cancel n 1)).comp (M.d (n - 1))

/-- Degree-`n` coboundary submodule `B^n(M) = im(d^{n-1} : M^{n-1} → M^n)`. -/
def DGModule.coboundaries {S : Type u} [CommRing S] {A : DGAlgebra S} (M : DGModule A) (n : ℤ) :
    Submodule S (M.part n) :=
  LinearMap.range (M.prevDiff n)

/-- Degree-`n` cohomology `S`-module `H^n(M) = Z^n(M) / B^n(M)`. -/
def DGModule.cohomology {S : Type u} [CommRing S] {A : DGAlgebra S} (M : DGModule A) (n : ℤ) :
    Type u :=
  M.cocycles n ⧸ (M.coboundaries n).comap (M.cocycles n).subtype

/-- Additive commutative group instance on `H^n(M)`. -/
instance instAddCommGroupCohomology {S : Type u} [CommRing S] {A : DGAlgebra S} (M : DGModule A)
    (n : ℤ) : AddCommGroup (M.cohomology n) :=
  Submodule.Quotient.addCommGroup _

/-- `S`-module instance on `H^n(M)`. -/
instance instModuleCohomology {S : Type u} [CommRing S] {A : DGAlgebra S} (M : DGModule A)
    (n : ℤ) : Module S (M.cohomology n) :=
  Submodule.Quotient.module _

/-- A dg-`A`-module `M` is supported in the degree interval `[lo, hi]`. -/
def DGModule.SupportedIn {S : Type u} [CommRing S] {A : DGAlgebra S} (M : DGModule A)
    (lo hi : ℤ) : Prop :=
  ∀ n : ℤ, (n < lo ∨ hi < n) → Subsingleton (M.part n)

/-- A dg-`A`-module `M` is bounded above if `M^n = 0` for all `n > hi` for some `hi : ℤ`. -/
def DGModule.IsBoundedAbove {S : Type u} [CommRing S] {A : DGAlgebra S} (M : DGModule A) : Prop :=
  ∃ hi : ℤ, ∀ n : ℤ, hi < n → Subsingleton (M.part n)

/-- A dg-`A`-module `M` is bounded below if `M^n = 0` for all `n < lo` for some `lo : ℤ`. -/
def DGModule.IsBoundedBelow {S : Type u} [CommRing S] {A : DGAlgebra S} (M : DGModule A) : Prop :=
  ∃ lo : ℤ, ∀ n : ℤ, n < lo → Subsingleton (M.part n)

/-- A dg-`A`-module `M` is bounded if `M^n = 0` outside some finite interval `[lo, hi]`. -/
def DGModule.IsBounded {S : Type u} [CommRing S] {A : DGAlgebra S} (M : DGModule A) : Prop :=
  ∃ lo hi : ℤ, M.SupportedIn lo hi

/-- A dg-`A`-module `M` has bounded cohomology if `H^n(M) = 0` outside some `[lo, hi]`. -/
def DGModule.HasBoundedCohomology {S : Type u} [CommRing S] {A : DGAlgebra S}
    (M : DGModule A) : Prop :=
  ∃ lo hi : ℤ, ∀ n : ℤ, (n < lo ∨ hi < n) → Subsingleton (M.cohomology n)

/-- A dg-`A`-module `M` is degreewise `S`-free if `M^n` is a free `S`-module for every `n : ℤ`. -/
def DGModule.IsDegreewiseFree {S : Type u} [CommRing S] {A : DGAlgebra S} (M : DGModule A) :
    Prop :=
  ∀ n : ℤ, Module.Free S (M.part n)

/-- A dg-`A`-module `M` is degreewise finitely generated `S`-free. -/
def DGModule.IsDegreewiseFiniteFree {S : Type u} [CommRing S] {A : DGAlgebra S}
    (M : DGModule A) : Prop :=
  ∀ n : ℤ, Module.Free S (M.part n) ∧ Module.Finite S (M.part n)

/-- A dg-`A`-module `M` is degreewise `S`-projective. -/
def DGModule.IsDegreewiseProjective {S : Type u} [CommRing S] {A : DGAlgebra S}
    (M : DGModule A) : Prop :=
  ∀ n : ℤ, Module.Projective S (M.part n)

/-- A dg-`A`-module `M` has free `S`-rank at most `r` in every degree `n : ℤ`. -/
def DGModule.HasDegreewiseRankLE {S : Type u} [CommRing S] {A : DGAlgebra S} (M : DGModule A)
    (r : ℕ) : Prop :=
  ∀ n : ℤ, ∃ (k : ℕ), k ≤ r ∧ Nonempty (M.part n ≃ₗ[S] (Fin k → S))

/-- A (degree-`0`, strict) morphism `φ : M → N` of left dg-`A`-modules: a family of `S`-linear
maps `φ^n : M^n →ₗ[S] N^n` commuting with differentials and with the graded `A`-action. -/
structure DGHom {S : Type u} [CommRing S] {A : DGAlgebra S} (M N : DGModule A) : Type u where
  /-- Degree-`n` component `φ^n : M^n →ₗ[S] N^n`. -/
  f : ∀ n : ℤ, M.part n →ₗ[S] N.part n
  /-- Compatibility with differentials `φ^{n+1}(d_M m) = d_N(φ^n m)`. -/
  comm_d : ∀ (n : ℤ) (m : M.part n), f (n + 1) (M.d n m) = N.d n (f n m)
  /-- Graded `A`-linearity `φ^{i+j}(a · m) = a · φ^j(m)`. -/
  comm_act : ∀ {i j : ℤ} (a : A.part i) (m : M.part j), f (i + j) (M.act a m) = N.act a (f j m)

/-- Identity morphism of a dg-`A`-module `M`. -/
def DGHom.id {S : Type u} [CommRing S] {A : DGAlgebra S} (M : DGModule A) : DGHom M M where
  f _ := LinearMap.id
  comm_d _ _ := rfl
  comm_act _ _ := rfl

/-- Composition `ψ.comp φ : L → N` of dg-`A`-module morphisms `φ : L → M` and `ψ : M → N`. -/
def DGHom.comp {S : Type u} [CommRing S] {A : DGAlgebra S} {L M N : DGModule A}
    (ψ : DGHom M N) (φ : DGHom L M) : DGHom L N where
  f n := (ψ.f n).comp (φ.f n)
  comm_d n m := (congrArg (ψ.f (n + 1)) (φ.comm_d n m)).trans (ψ.comm_d n (φ.f n m))
  comm_act a m := (congrArg (ψ.f _) (φ.comm_act a m)).trans (ψ.comm_act a (φ.f _ m))

/-- Restriction of a dg-`A`-module morphism `φ : M → N` to cocycles `Z^n(M) →ₗ[S] Z^n(N)`. -/
def DGHom.cocycleMap {S : Type u} [CommRing S] {A : DGAlgebra S} {M N : DGModule A}
    (φ : DGHom M N) (n : ℤ) : M.cocycles n →ₗ[S] N.cocycles n :=
  LinearMap.codRestrict (N.cocycles n) ((φ.f n).comp (M.cocycles n).subtype) fun z =>
    LinearMap.mem_ker.mpr ((φ.comm_d n z.1).symm.trans
      ((congrArg (φ.f (n + 1)) (LinearMap.mem_ker.mp z.2)).trans (map_zero (φ.f (n + 1)))))

/-- Compatibility of `φ : DGHom M N` with `prevDiff n`. -/
theorem DGHom.comm_prevDiff {S : Type u} [CommRing S] {A : DGAlgebra S} {M N : DGModule A}
    (φ : DGHom M N) (n : ℤ) (w : M.part (n - 1)) :
    φ.f n (M.prevDiff n w) = N.prevDiff n (φ.f (n - 1) w) :=
  Eq.rec (motive := fun k hk =>
      φ.f k (castLinear S M.part hk (M.d (n - 1) w)) =
        castLinear S N.part hk (N.d (n - 1) (φ.f (n - 1) w)))
    (φ.comm_d (n - 1) w) (sub_add_cancel n 1)

/-- Induced `S`-linear map `H^n(φ) : H^n(M) →ₗ[S] H^n(N)` on degree-`n` cohomology. -/
def DGHom.cohomologyMap {S : Type u} [CommRing S] {A : DGAlgebra S} {M N : DGModule A}
    (φ : DGHom M N) (n : ℤ) : M.cohomology n →ₗ[S] N.cohomology n :=
  Submodule.mapQ ((M.coboundaries n).comap (M.cocycles n).subtype)
    ((N.coboundaries n).comap (N.cocycles n).subtype) (φ.cocycleMap n)
    (fun _ hz => Exists.elim hz fun w hw => ⟨φ.f (n - 1) w, (φ.comm_prevDiff n w).symm.trans
      (congrArg (φ.f n) hw)⟩)

/-- A morphism `φ : M → N` of dg-`A`-modules is a quasi-isomorphism if `H^n(φ)` is bijective for
every `n : ℤ`. -/
def DGHom.IsQuasiIso {S : Type u} [CommRing S] {A : DGAlgebra S} {M N : DGModule A}
    (φ : DGHom M N) : Prop :=
  ∀ n : ℤ, Function.Bijective (φ.cohomologyMap n)

/-- Isomorphism of dg-`A`-modules in the derived category `D(A)`: existence of a finite zigzag of
quasi-isomorphisms connecting `M` and `N`. -/
def DerivedIso {S : Type u} [CommRing S] {A : DGAlgebra S} (M N : DGModule A) : Prop :=
  Relation.EqvGen (fun X Y : DGModule A => ∃ φ : DGHom X Y, φ.IsQuasiIso) M N

/-- A degree-`(-1)` dg-`A`-homotopy `h` from `φ` to `ψ` (`φ, ψ : DGHom M N`): `S`-linear maps
`h^n : M^n →ₗ[S] N^{n-1}` satisfying `h(a · m) = (-1)^{|a|} a · h(m)` and
`φ^n(m) - ψ^n(m) = d_N^{n-1}(h^n m) + h^{n+1}(d_M^n m)`. -/
structure DGHomotopy {S : Type u} [CommRing S] {A : DGAlgebra S} {M N : DGModule A}
    (φ ψ : DGHom M N) : Type u where
  /-- Degree-`n` component `h^n : M^n →ₗ[S] N^{n-1}`. -/
  h : ∀ n : ℤ, M.part n →ₗ[S] N.part (n - 1)
  /-- Graded `A`-linearity of degree `-1`: `h(a · m) = (-1)^{|a|} a · h(m)`. -/
  h_act : ∀ {i j : ℤ} (a : A.part i) (m : M.part j),
    h (i + j) (M.act a m) =
      koszulSign i • castPart (add_sub_assoc i j 1).symm (N.act a (h j m))
  /-- Cochain homotopy identity `φ^n(m) - ψ^n(m) = d_N(h^n m) + h^{n+1}(d_M m)`. -/
  htpy : ∀ (n : ℤ) (m : M.part n),
    φ.f n m - ψ.f n m =
      N.prevDiff n (h n m) + castPart (add_sub_cancel_right n 1) (h (n + 1) (M.d n m))

/-- Two dg-`A`-module morphisms `φ, ψ : M → N` are homotopic in `K(A)`. -/
def DGHomotopic {S : Type u} [CommRing S] {A : DGAlgebra S} {M N : DGModule A}
    (φ ψ : DGHom M N) : Prop :=
  Nonempty (DGHomotopy φ ψ)

/-- A Verdier left roof `M →[φ] Z ←[σ] N` representing a morphism `M → N` in `D(A) = K(A)[Qis⁻¹]`,
where `σ : N → Z` is a quasi-isomorphism. -/
structure VerdierRoof {S : Type u} [CommRing S] {A : DGAlgebra S} (M N : DGModule A) :
    Type (u + 1) where
  /-- Apex dg-`A`-module `Z`. -/
  apex : DGModule A
  /-- Forward leg `φ : M → Z`. -/
  fw : DGHom M apex
  /-- Backward quasi-isomorphism leg `σ : N → Z`. -/
  bw : DGHom N apex
  /-- The backward leg `σ` is a quasi-isomorphism. -/
  bw_qis : bw.IsQuasiIso

/-- Equality of Verdier left roofs `r₁, r₂ : M ⟶ N` in `D(A) = K(A)[Qis⁻¹]`: existence of a
dominating dg-`A`-module `W` and morphisms `u₁ : r₁.apex → W`, `u₂ : r₂.apex → W` such that
`u₁ ∘ r₁.bw` is a quasi-isomorphism and both `u₁ ∘ r₁.fw ~ u₂ ∘ r₂.fw` and
`u₁ ∘ r₁.bw ~ u₂ ∘ r₂.bw` in `K(A)`. -/
def VerdierRoofEq {S : Type u} [CommRing S] {A : DGAlgebra S} {M N : DGModule A}
    (r₁ r₂ : VerdierRoof M N) : Prop :=
  ∃ (W : DGModule A) (u₁ : DGHom r₁.apex W) (u₂ : DGHom r₂.apex W),
    (u₁.comp r₁.bw).IsQuasiIso ∧
    DGHomotopic (u₁.comp r₁.fw) (u₂.comp r₂.fw) ∧
    DGHomotopic (u₁.comp r₁.bw) (u₂.comp r₂.bw)

/-- The identity morphism `DGHom.id M` is a quasi-isomorphism. -/
theorem DGHom.id_isQuasiIso {S : Type u} [CommRing S] {A : DGAlgebra S} (M : DGModule A) :
    (DGHom.id M).IsQuasiIso := fun _ =>
  ⟨fun c₁ c₂ h =>
    Submodule.Quotient.induction_on _ c₁ (fun _ =>
      Submodule.Quotient.induction_on _ c₂ (fun _ h' => h')) h,
   fun c => ⟨c, Submodule.Quotient.induction_on _ c fun _ => rfl⟩⟩

/-- Identity Verdier left roof `M →[id] M ←[id] M` in `D(A) = K(A)[Qis⁻¹]`. -/
def VerdierRoof.id {S : Type u} [CommRing S] {A : DGAlgebra S} (M : DGModule A) :
    VerdierRoof M M where
  apex := M
  fw := DGHom.id M
  bw := DGHom.id M
  bw_qis := DGHom.id_isQuasiIso M

/-- Composition relation `VerdierComp r₁ r₂ r₃` (`r₃ = r₂ ∘ r₁` in `D(A) = K(A)[Qis⁻¹]`) for
`r₁ : L ⟶ M`, `r₂ : M ⟶ N`, `r₃ : L ⟶ N`, mediated by a homotopy-commutative Ore square
`r₁.apex →[v₁] W ←[v₂] r₂.apex` with `v₁` a quasi-isomorphism and `v₁ ∘ r₁.bw ~ v₂ ∘ r₂.fw`. -/
def VerdierComp {S : Type u} [CommRing S] {A : DGAlgebra S} {L M N : DGModule A}
    (r₁ : VerdierRoof L M) (r₂ : VerdierRoof M N) (r₃ : VerdierRoof L N) : Prop :=
  ∃ (v₁ : DGHom r₁.apex r₃.apex) (v₂ : DGHom r₂.apex r₃.apex),
    v₁.IsQuasiIso ∧
    DGHomotopic (v₁.comp r₁.bw) (v₂.comp r₂.fw) ∧
    r₃.fw = v₁.comp r₁.fw ∧
    r₃.bw = v₂.comp r₂.bw

/-- Isomorphism `M ≅ N` in the Verdier roof localization `D(A) = K(A)[Qis⁻¹]`: existence of
left roofs `r : M ⟶ N` and `s : N ⟶ M` with composites `s ∘ r` and `r ∘ s` equal in `D(A)` to
`id_M` and `id_N` respectively. -/
def VerdierIso {S : Type u} [CommRing S] {A : DGAlgebra S} (M N : DGModule A) : Prop :=
  ∃ (r : VerdierRoof M N) (s : VerdierRoof N M) (c₁ : VerdierRoof M M) (c₂ : VerdierRoof N N),
    VerdierComp r s c₁ ∧ VerdierRoofEq c₁ (VerdierRoof.id M) ∧
    VerdierComp s r c₂ ∧ VerdierRoofEq c₂ (VerdierRoof.id N)

/-- Homotopic morphisms of dg-`A`-modules induce identical maps on every cohomology group. -/
theorem DGHomotopic.cohomologyMap_eq {S : Type u} [CommRing S] {A : DGAlgebra S}
    {M N : DGModule A} {φ ψ : DGHom M N} (H : DGHomotopic φ ψ) (n : ℤ) :
    φ.cohomologyMap n = ψ.cohomologyMap n := by
  sorry

/-- **Theorem 1.1 (Equivalence of quasi-isomorphism zigzags, Verdier derived isomorphisms, and
two-step cospans).** For any commutative ring `S`, any cohomological dg-`S`-algebra `A`, and any
two dg-`A`-modules `M` and `N`, `DerivedIso M N` holds if and only if `VerdierIso M N` holds in the
Verdier roof localization `D(A) = K(A)[Qis⁻¹]`, and both are equivalent to the existence of a
single two-step quasi-isomorphism cospan `M →[φ] Z ←[σ] N` (with `Cyl(φ)` also validating the
mapping-cylinder projection and inclusion quasi-isomorphisms). -/
theorem derivedIso_iff_verdierIso {S : Type u} [CommRing S] {A : DGAlgebra S}
    (M N : DGModule A) :
    DerivedIso M N ↔ VerdierIso M N := by
  sorry

/-- Every derived isomorphism `DerivedIso M N` induces an `S`-linear isomorphism
`H^n(M) ≃ₗ[S] H^n(N)` on every cohomology group `n : ℤ`. -/
theorem derivedIso_cohomology_linearEquiv {S : Type u} [CommRing S] {A : DGAlgebra S}
    {M N : DGModule A} (h : DerivedIso M N) (n : ℤ) :
    Nonempty (M.cohomology n ≃ₗ[S] N.cohomology n) := by
  sorry

/-- **Corollary 2.5a (Failure over every commutative regular local Noetherian ring).** For every
commutative regular local Noetherian ring `S` (of arbitrary Krull dimension `d ≥ 0`), there exist a
bounded, total-rank-`3` degreewise finitely generated `S`-free, connected, graded-commutative and
strictly commutative cohomological dg-`S`-algebra `A` (supported in `{-2, 0, 2}`) and a
bounded-above, degreewise finitely generated `S`-free (rank `≤ 3`) dg-`A`-module `M` with bounded
cohomology such that no bounded (indeed, no bounded-below) dg-`A`-module `N` satisfies
`DerivedIso M N`. -/
theorem regularLocal_disproof_every_ring (S : Type u) [CommRing S] [IsRegularLocalRing S] :
    ∃ (A : DGAlgebra S) (M : DGModule A),
      A.SupportedIn (-2) 2 ∧ A.IsBounded ∧ A.IsDegreewiseFree ∧ A.IsDegreewiseFiniteFree ∧
      A.HasScalarDegreeZero ∧ A.IsGradedCommutative ∧ A.IsStrictlyCommutative ∧
      M.IsBoundedAbove ∧ M.HasDegreewiseRankLE 3 ∧ M.IsDegreewiseFree ∧
      M.IsDegreewiseFiniteFree ∧ M.HasBoundedCohomology ∧
      ¬ ∃ N : DGModule A, N.IsBounded ∧ DerivedIso M N := by
  sorry

/-- **Corollary 2.5b (Main Disproof of MathOverflow Question 50236 — bounded model version).** It
is false that for every commutative regular local Noetherian base ring `S`, every bounded
degreewise `S`-free graded-commutative cohomological dg-`S`-algebra `A`, and every bounded-above
dg-`A`-module `M` with bounded cohomology, there exists a bounded dg-`A`-module `N` isomorphic to
`M` in `D(A)`. -/
theorem not_bounded_derived_model :
    ¬ (∀ (S : Type u) [CommRing S] [IsRegularLocalRing S] (A : DGAlgebra S),
        A.IsBounded → A.IsDegreewiseFree → A.IsGradedCommutative →
        ∀ M : DGModule A, M.IsBoundedAbove → M.HasBoundedCohomology →
          ∃ N : DGModule A, N.IsBounded ∧ DerivedIso M N) := by
  sorry

/-- **Corollary 2.5c (Disproof of MathOverflow Question 50236 — `S`-free model version).** It is
also false that when `M` is additionally assumed degreewise `S`-free (or even degreewise finitely
generated `S`-free of rank at most `3`), there exists a bounded degreewise `S`-free dg-`A`-module
`N` isomorphic to `M` in `D(A)`. -/
theorem not_bounded_free_derived_model :
    ¬ (∀ (S : Type u) [CommRing S] [IsRegularLocalRing S] (A : DGAlgebra S),
        A.IsBounded → A.IsDegreewiseFree → A.IsGradedCommutative →
        ∀ M : DGModule A, M.IsBoundedAbove → M.IsDegreewiseFree → M.HasBoundedCohomology →
          ∃ N : DGModule A, N.IsBounded ∧ N.IsDegreewiseFree ∧ DerivedIso M N) := by
  sorry

/-- **Theorem 3.1 (Sharp canonical truncation in `[lo, hi]` for non-positive dg-algebras `q = 0`).**
For any commutative ring `S`, any (not necessarily commutative or bounded-below) cohomological
dg-`S`-algebra `A` with `A^i = 0` for all `i > 0`, and any (possibly two-sided-unbounded) left
dg-`A`-module `M` with `H^n(M) = 0` for `n < lo` and `n > hi`, there exists a two-step
quasi-isomorphism span `M ←[ι] L →[π] N` (hence `DerivedIso M N`) whose target `N` is supported in
`[lo, hi]` (and hence bounded). -/
theorem bounded_derivedModel_of_nonpos {S : Type u} [CommRing S] {A : DGAlgebra S}
    (hA : ∀ i : ℤ, 0 < i → Subsingleton (A.part i)) (M : DGModule A) (lo hi : ℤ)
    (hcoh : ∀ n : ℤ, (n < lo ∨ hi < n) → Subsingleton (M.cohomology n)) :
    ∃ N : DGModule A, N.SupportedIn lo hi ∧ N.IsBounded ∧ DerivedIso M N := by
  sorry

/-- **Theorem 3.2a (One-step surjective truncation in `[a - 1, D]` for bounded-above modules when
`q ≤ 1`).** For any commutative ring `S`, any (not necessarily commutative or bounded-below)
cohomological dg-`S`-algebra `A` with arbitrary differential and `A^i = 0` for all `i ≥ 2`, and any
left dg-`A`-module `M` with `M^n = 0` for all `n > D` and `H^n(M) = 0` for all `n < a`, there
exists a bounded dg-`A`-module `N` supported in `[a - 1, D]` together with a surjective
quasi-isomorphism `π : M → N` (and hence `DerivedIso M N`). -/
theorem bounded_derivedModel_of_le_one_boundedAbove {S : Type u} [CommRing S] {A : DGAlgebra S}
    (hA : ∀ i : ℤ, 2 ≤ i → Subsingleton (A.part i)) (M : DGModule A) (a D : ℤ)
    (hD : ∀ n : ℤ, D < n → Subsingleton (M.part n))
    (ha : ∀ n : ℤ, n < a → Subsingleton (M.cohomology n)) :
    ∃ (N : DGModule A) (π : DGHom M N),
      N.SupportedIn (a - 1) D ∧ N.IsBounded ∧
      (∀ n : ℤ, Function.Surjective (π.f n)) ∧ π.IsQuasiIso ∧ DerivedIso M N := by
  sorry

/-- **Theorem 3.2b (Two-step truncation roof in `[a - 1, b + 2]` for arbitrary unbounded modules
when `q ≤ 1`).** For any commutative ring `S`, any (not necessarily commutative or bounded-below)
cohomological dg-`S`-algebra `A` with arbitrary differential and `A^i = 0` for all `i ≥ 2`, and any
(even two-sided-unbounded) left dg-`A`-module `M` with `H^n(M) = 0` outside `[a, b]`, there exists
a bounded dg-`A`-module `N` supported in `[a - 1, b + 2]` with `DerivedIso M N`. -/
theorem bounded_derivedModel_of_le_one {S : Type u} [CommRing S] {A : DGAlgebra S}
    (hA : ∀ i : ℤ, 2 ≤ i → Subsingleton (A.part i)) (M : DGModule A) (a b : ℤ)
    (hcoh : ∀ n : ℤ, (n < a ∨ b < n) → Subsingleton (M.cohomology n)) :
    ∃ N : DGModule A, N.SupportedIn (a - 1) (b + 2) ∧ N.IsBounded ∧ DerivedIso M N := by
  sorry

/-- Inductive upper bound `pd_S(M) ≤ g` on the projective dimension of an `S`-module `M : Type u`:
`pd_S(M) ≤ 0` asserts that `M` is `S`-projective, and `pd_S(M) ≤ g + 1` asserts the existence of a
short exact sequence `0 → K → P → M → 0` of `S`-modules in `Type u` with `P` projective and
`pd_S(K) ≤ g`. -/
inductive HasProjDimLE (S : Type u) [CommRing S] :
    ∀ (M : Type u) [AddCommGroup M] [Module S M], ℕ → Prop
  | zero (M : Type u) [AddCommGroup M] [Module S M] :
      Module.Projective S M → HasProjDimLE S M 0
  | succ {g : ℕ} (M P K : Type u) [AddCommGroup M] [Module S M]
      [AddCommGroup P] [Module S P] [AddCommGroup K] [Module S K]
      (i : K →ₗ[S] P) (π : P →ₗ[S] M) :
      Module.Projective S P → Function.Injective i → Function.Surjective π →
      LinearMap.range i = LinearMap.ker π → HasProjDimLE S K g → HasProjDimLE S M (g + 1)

/-- Upper bound `gldim(S) ≤ g` on the global dimension of a commutative ring `S : Type u`: every
`S`-module `M : Type u` (finitely or infinitely generated) has projective dimension at most `g`. -/
def HasGlobalDimLE (S : Type u) [CommRing S] (g : ℕ) : Prop :=
  ∀ (M : Type u) [AddCommGroup M] [Module S M], HasProjDimLE S M g

/-- **Theorem 4.1 (Kaplansky's theorem for projective modules over commutative local rings).**
Every projective module `P : Type u` (of arbitrary, not necessarily finite or countable, rank)
over a commutative local ring `S : Type u` is free. -/
theorem kaplansky_free_of_projective_of_isLocalRing (S : Type u) [CommRing S] [IsLocalRing S]
    (P : Type u) [AddCommGroup P] [Module S P] [Module.Projective S P] :
    Module.Free S P := by
  sorry

/-- **Theorem 4.2 (Auslander--Buchsbaum--Serre global dimension bound for regular local rings).**
Every commutative regular local Noetherian ring `S : Type u` is an integral domain and has global
dimension at most `(IsLocalRing.maximalIdeal S).spanFinrank` (the common value of its Krull
dimension and the `S / 𝔪`-dimension of its cotangent space `𝔪 / 𝔪²`) across all `S`-modules. -/
theorem auslander_buchsbaum_serre_globalDimLE (S : Type u) [CommRing S] [IsRegularLocalRing S] :
    IsDomain S ∧ HasGlobalDimLE S (IsLocalRing.maximalIdeal S).spanFinrank := by
  sorry

/-- **Theorem 4.3 (`S`-projective and `S`-free lower truncation in `[a - g, D]` for connected
nonnegatively graded dg-algebras).** Let `S : Type u` be a commutative ring with
`HasGlobalDimLE S g`, let `A : DGAlgebra S` satisfy `A^i = 0` for all `i < 0` and
`A.HasScalarDegreeZero` (`A^0 = S · 1`, with `A` not necessarily commutative and `d_A` arbitrary),
and let `M : DGModule A` be degreewise `S`-projective with `M^n = 0` for `n > D` and
`H^n(M) = 0` for `n < a`. Then there exists a bounded degreewise `S`-projective dg-`A`-module `N`
supported in `[a - g, D]` with an injective quasi-isomorphism `ι : N → M` (hence `DerivedIso M N`);
moreover `N` is degreewise `S`-free whenever `S` is local (by Theorem 4.1), and degreewise
finitely generated `S`-free whenever `S` is local Noetherian and `M` is degreewise finitely
generated. -/
theorem bounded_free_derivedModel_of_nonneg_connected {S : Type u} [CommRing S] {g : ℕ}
    (hg : HasGlobalDimLE S g) {A : DGAlgebra S}
    (hA : ∀ i : ℤ, i < 0 → Subsingleton (A.part i)) (hconn : A.HasScalarDegreeZero)
    (M : DGModule A) (hproj : M.IsDegreewiseProjective) (a D : ℤ)
    (hD : ∀ n : ℤ, D < n → Subsingleton (M.part n))
    (ha : ∀ n : ℤ, n < a → Subsingleton (M.cohomology n)) :
    ∃ (N : DGModule A) (ι : DGHom N M),
      N.SupportedIn (a - (g : ℤ)) D ∧ N.IsBounded ∧ N.IsDegreewiseProjective ∧
      ([IsLocalRing S] → N.IsDegreewiseFree) ∧
      ([IsLocalRing S] → [IsNoetherianRing S] →
        (∀ n : ℤ, Module.Finite S (M.part n)) → N.IsDegreewiseFiniteFree) ∧
      (∀ n : ℤ, Function.Injective (ι.f n)) ∧ ι.IsQuasiIso ∧ DerivedIso M N := by
  sorry

/-- **Corollary 4.3a (Regular local positive case for connected nonnegatively graded dg-algebras).**
Over any commutative regular local Noetherian ring `S : Type u` with
`g = (IsLocalRing.maximalIdeal S).spanFinrank`, if `A : DGAlgebra S` has `A^i = 0` for all `i < 0`
and `A.HasScalarDegreeZero`, then every bounded-above degreewise `S`-free dg-`A`-module `M` with
bounded cohomology is quasi-isomorphic (via an injective quasi-isomorphism) to a bounded degreewise
`S`-free dg-`A`-module `N` (also degreewise finitely generated `S`-free whenever `M` is). -/
theorem regularLocal_bounded_free_of_nonneg_connected (S : Type u) [CommRing S]
    [IsRegularLocalRing S] {A : DGAlgebra S}
    (hA : ∀ i : ℤ, i < 0 → Subsingleton (A.part i)) (hconn : A.HasScalarDegreeZero)
    (M : DGModule A) (hfree : M.IsDegreewiseFree) (hba : M.IsBoundedAbove)
    (hbc : M.HasBoundedCohomology) :
    ∃ N : DGModule A, N.IsBounded ∧ N.IsDegreewiseFree ∧
      (M.IsDegreewiseFiniteFree → N.IsDegreewiseFiniteFree) ∧ DerivedIso M N := by
  sorry

/-- **Theorem 4.4 (`S`-projective and `S`-free lower truncation in `[a - g, D]` for arbitrary
nonpositively graded dg-algebras).** Let `S : Type u` be a commutative ring with
`HasGlobalDimLE S g`, let `A : DGAlgebra S` satisfy `A^i = 0` for all `i > 0` (with arbitrary
non-connected `A^0`, arbitrary differential, and no commutativity hypothesis), and let
`M : DGModule A` be degreewise `S`-projective with `M^n = 0` for `n > D` and `H^n(M) = 0` for
`n < a`. Then the canonical quotient in `[a - g, D]` is a bounded degreewise `S`-projective
dg-`A`-module `N` admitting a surjective quasi-isomorphism `π : M → N` (hence `DerivedIso M N`),
degreewise `S`-free when `S` is local, and degreewise finitely generated `S`-free when `S` is local
and `M` is degreewise finitely generated. -/
theorem bounded_free_derivedModel_of_nonpos_globalDim {S : Type u} [CommRing S] {g : ℕ}
    (hg : HasGlobalDimLE S g) {A : DGAlgebra S}
    (hA : ∀ i : ℤ, 0 < i → Subsingleton (A.part i))
    (M : DGModule A) (hproj : M.IsDegreewiseProjective) (a D : ℤ)
    (hD : ∀ n : ℤ, D < n → Subsingleton (M.part n))
    (ha : ∀ n : ℤ, n < a → Subsingleton (M.cohomology n)) :
    ∃ (N : DGModule A) (π : DGHom M N),
      N.SupportedIn (a - (g : ℤ)) D ∧ N.IsBounded ∧ N.IsDegreewiseProjective ∧
      ([IsLocalRing S] → N.IsDegreewiseFree) ∧
      ([IsLocalRing S] → (∀ n : ℤ, Module.Finite S (M.part n)) → N.IsDegreewiseFiniteFree) ∧
      (∀ n : ℤ, Function.Surjective (π.f n)) ∧ π.IsQuasiIso ∧ DerivedIso M N := by
  sorry

/-- **Corollary 4.4a (Regular local positive case for nonpositively graded dg-algebras).**
Over any commutative regular local Noetherian ring `S : Type u`, if `A : DGAlgebra S` satisfies
`A^i = 0` for all `i > 0` (arbitrary `A^0`, arbitrary differential, not necessarily commutative),
then every bounded-above degreewise `S`-free dg-`A`-module `M` with bounded cohomology admits a
surjective quasi-isomorphism onto a bounded degreewise `S`-free dg-`A`-module `N` (also degreewise
finitely generated `S`-free whenever `M` is). -/
theorem regularLocal_bounded_free_of_nonpos (S : Type u) [CommRing S] [IsRegularLocalRing S]
    {A : DGAlgebra S} (hA : ∀ i : ℤ, 0 < i → Subsingleton (A.part i))
    (M : DGModule A) (hfree : M.IsDegreewiseFree) (hba : M.IsBoundedAbove)
    (hbc : M.HasBoundedCohomology) :
    ∃ N : DGModule A, N.IsBounded ∧ N.IsDegreewiseFree ∧
      (M.IsDegreewiseFiniteFree → N.IsDegreewiseFiniteFree) ∧ DerivedIso M N := by
  sorry

/-- **Theorem 5.1 (Sharpness of degree-zero connectivity `A^0 ≅ S` for every `q ≥ 2`).** For every
nontrivial commutative ring `S : Type u` and every `q ≥ 2`, there exist a cohomological
dg-`S`-algebra `B` concentrated in `[0, q]` (with zero differential, degreewise finitely generated
`S`-free of total `S`-rank `3` with `B^0 ≃ S²` and `B^q ≃ S`, strictly graded-commutative and
strictly commutative, and non-connected `¬ B.HasScalarDegreeZero`) and a left dg-`B`-module `L`
bounded above at `0`, degreewise finitely generated `S`-free of `S`-rank at most `2` in every
degree, and with bounded cohomology concentrated in `{-1, 0}` (`H^0(L) ≃ₗ[S] S`,
`H^{-1}(L) ≃ₗ[S] S`), such that `L` admits no bounded-below (and hence no bounded) derived model
`N` in `D(B)`. -/
theorem nonconnected_nonneg_no_boundedBelow_derivedModel (S : Type u) [CommRing S] [Nontrivial S]
    {q : ℕ} (hq : 2 ≤ q) :
    ∃ (B : DGAlgebra S) (L : DGModule B),
      B.SupportedIn 0 (q : ℤ) ∧ B.IsBounded ∧ B.IsDegreewiseFree ∧ B.IsDegreewiseFiniteFree ∧
      B.IsGradedCommutative ∧ B.IsStrictlyCommutative ∧ ¬ B.HasScalarDegreeZero ∧
      L.IsBoundedAbove ∧ L.HasDegreewiseRankLE 2 ∧ L.IsDegreewiseFree ∧
      L.IsDegreewiseFiniteFree ∧ L.HasBoundedCohomology ∧
      Nonempty (L.cohomology 0 ≃ₗ[S] S) ∧ Nonempty (L.cohomology (-1) ≃ₗ[S] S) ∧
      ¬ ∃ N : DGModule B, N.IsBoundedBelow ∧ DerivedIso L N := by
  sorry

/-- **Theorem 5.2 (Sharpness of regularity of the local Noetherian base ring `S` for bounded
`S`-free derived models, even for `A = S` in `[0, 0]`).** For every field `K : Type u`, there
exist a commutative local Noetherian ring `R : Type u` with `¬ IsRegularLocalRing R` (namely the
Artinian ring of dual numbers `R = K[X] / (X²)`), a cohomological dg-`R`-algebra `A` supported in
`[0, 0]` (`A^0 = R`, `d_A = 0`, connected, bounded, degreewise finitely generated `R`-free, and
strictly graded-commutative), and a left dg-`A`-module `P` bounded above at `0`, degreewise
finitely generated `R`-free of `R`-rank at most `1`, with bounded cohomology concentrated in degree
`0` (and admitting a bounded derived model supported in `[0, 0]` by Theorem 3.1), such that `P`
admits no bounded degreewise `R`-projective — and in particular no bounded degreewise `R`-free —
derived model `N` in `D(A)`. -/
theorem nonregular_local_base_no_bounded_free_model (K : Type u) [Field K] :
    ∃ (R : Type u) (_ : CommRing R) (_ : IsLocalRing R) (_ : IsNoetherianRing R),
      ¬ IsRegularLocalRing R ∧
      ∃ (A : DGAlgebra R) (P : DGModule A),
        A.SupportedIn 0 0 ∧ A.IsBounded ∧ A.HasScalarDegreeZero ∧
        A.IsDegreewiseFree ∧ A.IsDegreewiseFiniteFree ∧ A.IsGradedCommutative ∧
        P.IsBoundedAbove ∧ P.HasDegreewiseRankLE 1 ∧ P.IsDegreewiseFree ∧
        P.IsDegreewiseFiniteFree ∧ P.HasBoundedCohomology ∧
        (∃ N₀ : DGModule A, N₀.SupportedIn 0 0 ∧ N₀.IsBounded ∧ DerivedIso P N₀) ∧
        (¬ ∃ N : DGModule A, N.IsBounded ∧ N.IsDegreewiseProjective ∧ DerivedIso P N) ∧
        (¬ ∃ N : DGModule A, N.IsBounded ∧ N.IsDegreewiseFree ∧ DerivedIso P N) := by
  sorry

/-- **Theorem 6.1 (Exact support-interval classification on `[-p, q]` over every commutative
regular local Noetherian ring).** For every commutative regular local Noetherian ring `S : Type u`
and every pair of natural numbers `p, q : ℕ`, every connected (`A^0 = S · 1`), degreewise
`S`-free, graded-commutative cohomological dg-`S`-algebra `A` supported in `[-(p : ℤ), (q : ℤ)]`
has the property that every bounded-above degreewise `S`-free left dg-`A`-module `M` with bounded
cohomology admits a bounded derived model `N` in `D(A)` if and only if `p = 0 ∨ q ≤ 1`. (Moreover,
whenever `p = 0` or `q = 0`, `N` can also be chosen degreewise `S`-free by Corollaries 4.3a and
4.4a.) -/
theorem support_interval_bounded_derivedModel_iff (S : Type u) [CommRing S]
    [IsRegularLocalRing S] (p q : ℕ) :
    (∀ A : DGAlgebra S,
      A.SupportedIn (-(p : ℤ)) (q : ℤ) → A.HasScalarDegreeZero →
      A.IsDegreewiseFree → A.IsGradedCommutative →
      ∀ M : DGModule A, M.IsBoundedAbove → M.IsDegreewiseFree → M.HasBoundedCohomology →
        ∃ N : DGModule A, N.IsBounded ∧ DerivedIso M N) ↔
    (p = 0 ∨ q ≤ 1) := by
  sorry

/-- **Corollary 6.2 (Exact support-interval classification over every field, simultaneously for
bounded and bounded degreewise free derived models).** Over any field `K : Type u` and for any
`p, q : ℕ`, the following are equivalent: (i) `p = 0 ∨ q ≤ 1`; (ii) for every connected
cohomological dg-`K`-algebra `A` supported in `[-(p : ℤ), (q : ℤ)]` (even noncommutative and with
arbitrary differential) and every bounded-above dg-`A`-module `M` with bounded cohomology, there
exists a bounded degreewise `K`-free dg-`A`-module `N` with `DerivedIso M N`; (iii) the same holds
without `K`-freeness of `N` for degreewise `K`-free graded-commutative `A` and degreewise `K`-free
`M`. -/
theorem field_support_interval_bounded_derivedModel_iff (K : Type u) [Field K] (p q : ℕ) :
    ((∀ A : DGAlgebra K, A.SupportedIn (-(p : ℤ)) (q : ℤ) → A.HasScalarDegreeZero →
        ∀ M : DGModule A, M.IsBoundedAbove → M.HasBoundedCohomology →
          ∃ N : DGModule A, N.IsBounded ∧ N.IsDegreewiseFree ∧ DerivedIso M N) ↔
      (p = 0 ∨ q ≤ 1)) ∧
    ((∀ A : DGAlgebra K, A.SupportedIn (-(p : ℤ)) (q : ℤ) → A.HasScalarDegreeZero →
        A.IsDegreewiseFree → A.IsGradedCommutative →
        ∀ M : DGModule A, M.IsBoundedAbove → M.HasBoundedCohomology →
          ∃ N : DGModule A, N.IsBounded ∧ DerivedIso M N) ↔
      (p = 0 ∨ q ≤ 1)) := by
  sorry

/-- **Theorem 6.3 (Exact support-interval classification on `[-p, q]` without connectivity, over
every nontrivial commutative ring).** For every nontrivial commutative ring `S : Type u` and every
`p, q : ℕ`, dropping degree-zero connectivity `A^0 = S · 1`, both the bounded-above
degreewise-`S`-free graded-commutative bounded-model property on `[-(p : ℤ), (q : ℤ)]` and the
unrestricted (not necessarily commutative, two-sided-unbounded `M`) bounded-model property on
`[-(p : ℤ), (q : ℤ)]` hold if and only if `q ≤ 1`. -/
theorem unconnected_support_interval_bounded_derivedModel_iff (S : Type u) [CommRing S]
    [Nontrivial S] (p q : ℕ) :
    ((∀ A : DGAlgebra S, A.SupportedIn (-(p : ℤ)) (q : ℤ) →
        A.IsDegreewiseFree → A.IsGradedCommutative →
        ∀ M : DGModule A, M.IsBoundedAbove → M.IsDegreewiseFree → M.HasBoundedCohomology →
          ∃ N : DGModule A, N.IsBounded ∧ DerivedIso M N) ↔ q ≤ 1) ∧
    ((∀ A : DGAlgebra S, A.SupportedIn (-(p : ℤ)) (q : ℤ) →
        ∀ M : DGModule A, M.HasBoundedCohomology →
          ∃ N : DGModule A, N.IsBounded ∧ DerivedIso M N) ↔ q ≤ 1) := by
  sorry

/-- **Proposition 6.4 (Realization of commutative regular local Noetherian rings in every finite
Krull dimension `d ≥ 0`).** For every field `K : Type u` and every `d : ℕ`, there exists a
commutative regular local Noetherian ring `S : Type u` of Krull dimension `d`, maximal-ideal
generator rank `d`, and global dimension at most `d` (obtained by iterated localization of `S[X]`
at `(𝔪_S, X)`). -/
theorem exists_regularLocalRing_of_krullDim (K : Type u) [Field K] (d : ℕ) :
    ∃ (S : Type u) (_ : CommRing S) (_ : IsRegularLocalRing S),
      ringKrullDim S = (d : WithBot ℕ∞) ∧
      (IsLocalRing.maximalIdeal S).spanFinrank = d ∧
      HasGlobalDimLE S d := by
  sorry

end Mathoverflow50236

end
