/-
Every gauge algebra.

The gauge algebra is a finite family of simple algebras and any number of factors U(1). SU(3) and SU(2) are given by their
representations. For every other simple algebra a few facts on its small representations are listed in the structure `Other`. They are
read off from the tables of representations, and they are true for every compact simple Lie algebra that is not SU(2) or SU(3).

This file contains the definitions, the counting of components and anomalies, and the bounds:

* a content without cubic anomaly that the simple factors distinguish from its conjugate has at least 12 components;
* at least 15, if the number of copies is odd, two or more, the anomalies cancel and no mass is allowed.
-/
import AtLeastThree

set_option autoImplicit false

open scoped Classical

namespace Paper2

/-! ## Simple algebras -/

/-- A compact simple Lie algebra other than SU(2) and SU(3), with what is used of its representations. -/
structure Other where
  /-- the irreducible representations -/
  Rep : Type
  /-- the trivial one -/
  one : Rep
  conj : Rep → Rep
  dim : Rep → ℕ
  /-- the cubic anomaly, 1 for the defining representation of SU(n) -/
  cubic : Rep → ℤ
  /-- the index -/
  index : Rep → ℕ
  /-- the invariant form of a self-conjugate representation is antisymmetric -/
  pseudo : Rep → Prop
  /-- a necessary condition for an invariant in the product of three representations -/
  couples : Rep → Rep → Rep → Prop
  /-- the number of generators -/
  size : ℕ
  -- general facts
  conj_conj : ∀ r, conj (conj r) = r
  conj_one : conj one = one
  dim_one : dim one = 1
  dim_conj : ∀ r, dim (conj r) = dim r
  cubic_conj : ∀ r, cubic (conj r) = -cubic r
  index_conj : ∀ r, index (conj r) = index r
  index_pos : ∀ r, r ≠ one → 0 < index r
  couples_one : ∀ r s, couples r s one → s = conj r
  pseudo_one : ¬ pseudo one
  -- facts from the tables
  ten_le : 10 ≤ size
  four_le : ∀ r, r ≠ one → 4 ≤ dim r
  complex_size : ∀ r, conj r ≠ r → 15 ≤ size
  small : ∀ r, conj r ≠ r → dim r ≤ 14 → (cubic r = 1 ∨ cubic r = -1) ∨ (dim r = 10 ∧ (cubic r = 8 ∨ cubic r = -8))
  partner : ∀ r s, conj r ≠ r → conj s ≠ s → dim r + dim s ≤ 14 → cubic r + cubic s = 0 → s = conj r

/-- A simple factor of the gauge algebra. -/
inductive Alg where
  | su3
  | su2
  | other (S : Other)

namespace Alg

/-- Representations: Dynkin labels for SU(3), twice the spin for SU(2). -/
def Rep : Alg → Type
  | su3 => ℕ × ℕ
  | su2 => ℕ
  | other S => S.Rep

def one : (a : Alg) → a.Rep
  | su3 => ((0, 0) : ℕ × ℕ)
  | su2 => (0 : ℕ)
  | other S => S.one

def conj : (a : Alg) → a.Rep → a.Rep
  | su3 => fun r : ℕ × ℕ => ((r.2, r.1) : ℕ × ℕ)
  | su2 => fun r => r
  | other S => S.conj

def dim : (a : Alg) → a.Rep → ℕ
  | su3 => fun r : ℕ × ℕ => colorDim r.1 r.2
  | su2 => fun t : ℕ => t + 1
  | other S => S.dim

def cubic : (a : Alg) → a.Rep → ℤ
  | su3 => fun r : ℕ × ℕ => colorCubic r.1 r.2
  | su2 => fun _ => 0
  | other S => S.cubic

def index : (a : Alg) → a.Rep → ℕ
  | su3 => fun r : ℕ × ℕ => colorIndex r.1 r.2
  | su2 => fun t : ℕ => weakIndex t
  | other S => S.index

def pseudo : (a : Alg) → a.Rep → Prop
  | su3 => fun _ => False
  | su2 => fun t : ℕ => Odd t
  | other S => S.pseudo

/-- What an invariant in the product of three representations requires. It is a necessary condition and not a sufficient one. For SU(3) the center acts trivially, and if the third is trivial
the two others are conjugate. For SU(2) the spins satisfy the triangle rule. -/
def couples : (a : Alg) → a.Rep → a.Rep → a.Rep → Prop
  | su3 => fun r s t : ℕ × ℕ => (3 : ℤ) ∣ ((r.1 : ℤ) - r.2) + ((s.1 : ℤ) - s.2) + ((t.1 : ℤ) - t.2) ∧ (t = (0, 0) → s = (r.2, r.1))
  | su2 => fun r s t : ℕ => Even (r + s + t) ∧ r ≤ s + t ∧ s ≤ r + t ∧ t ≤ r + s
  | other S => S.couples

/-- The number of generators. -/
def size : Alg → ℕ
  | su3 => 8
  | su2 => 3
  | other S => S.size

/-- The labels of a representation of SU(3), and (0,0) for the other algebras. -/
def pq : (a : Alg) → a.Rep → ℕ × ℕ
  | su3 => fun r => r
  | su2 => fun _ => (0, 0)
  | other _ => fun _ => (0, 0)

/-- Twice the spin of a representation of SU(2), and 0 for the other algebras. -/
def spin : (a : Alg) → a.Rep → ℕ
  | su3 => fun _ => 0
  | su2 => fun t => t
  | other _ => fun _ => 0

theorem conj_conj (a : Alg) (r : a.Rep) : a.conj (a.conj r) = r := by
  cases a with
  | su3 => rfl
  | su2 => rfl
  | other S => exact S.conj_conj r

theorem conj_one (a : Alg) : a.conj a.one = a.one := by
  cases a with
  | su3 => rfl
  | su2 => rfl
  | other S => exact S.conj_one

theorem dim_one (a : Alg) : a.dim a.one = 1 := by
  cases a with
  | su3 => show colorDim 0 0 = 1; decide
  | su2 => rfl
  | other S => exact S.dim_one

theorem dim_conj (a : Alg) (r : a.Rep) : a.dim (a.conj r) = a.dim r := by
  cases a with
  | su3 => exact colorDim_swap _ _
  | su2 => rfl
  | other S => exact S.dim_conj r

theorem cubic_conj (a : Alg) (r : a.Rep) : a.cubic (a.conj r) = -a.cubic r := by
  cases a with
  | su3 => exact colorCubic_swap _ _
  | su2 => rfl
  | other S => exact S.cubic_conj r

theorem index_conj (a : Alg) (r : a.Rep) : a.index (a.conj r) = a.index r := by
  cases a with
  | su3 => exact colorIndex_swap _ _
  | su2 => rfl
  | other S => exact S.index_conj r

/-- The only representation of dimension 1 is the trivial one, and only SU(2) has one of dimension 2. -/
theorem dim_cases (a : Alg) (r : a.Rep) : r = a.one ∨ (a = su2 ∧ a.dim r = a.spin r + 1 ∧ 1 ≤ a.spin r) ∨ 3 ≤ a.dim r := by
  cases a with
  | su3 =>
    obtain ⟨p, q⟩ := (r : ℕ × ℕ)
    by_cases h : p + q = 0
    · left
      obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
      rfl
    · right; right
      have h1 := le_colorDim p q
      have h2 : 3 ≤ (p + q + 1) * (p + q + 2) / 2 := by
        rw [Nat.le_div_iff_mul_le (by norm_num)]
        nlinarith [Nat.pos_of_ne_zero h]
      exact h2.trans h1
  | su2 =>
    have key : ∀ t : ℕ, t = 0 ∨ 1 ≤ t := fun t => by omega
    rcases key r with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨rfl, rfl, h⟩)
  | other S =>
    by_cases h : r = S.one
    · exact Or.inl h
    · exact Or.inr (Or.inr (by have := S.four_le r h; exact le_trans (by norm_num) this))

theorem one_le_dim (a : Alg) (r : a.Rep) : 1 ≤ a.dim r := by
  rcases a.dim_cases r with h | ⟨-, h, -⟩ | h
  · rw [h, dim_one]
  · omega
  · omega

theorem eq_one_of_dim {a : Alg} {r : a.Rep} (h : a.dim r = 1) : r = a.one := by
  rcases a.dim_cases r with h' | ⟨-, h1, h2⟩ | h'
  · exact h'
  · omega
  · omega

/-- A representation that is not equivalent to its conjugate has at least 3 dimensions. -/
theorem three_le_of_complex {a : Alg} {r : a.Rep} (h : a.conj r ≠ r) : 3 ≤ a.dim r := by
  rcases a.dim_cases r with h' | ⟨rfl, -, -⟩ | h'
  · exact absurd (by rw [h', conj_one]) h
  · exact absurd rfl h
  · exact h'

theorem partner {a : Alg} {S : Other} (h : a = other S) (r s : a.Rep) (hr : a.conj r ≠ r) (hs : a.conj s ≠ s)
    (h14 : a.dim r + a.dim s ≤ 14) (h0 : a.cubic r + a.cubic s = 0) : s = a.conj r := by
  subst h
  exact S.partner r s hr hs h14 h0

theorem cubic_of_real {a : Alg} {r : a.Rep} (h : a.conj r = r) : a.cubic r = 0 := by
  have := a.cubic_conj r
  rw [h] at this
  omega

end Alg

/-! ## Fields and contents -/

variable {I ι : Type} [Fintype I] {A : I → Alg}

/-- A left-handed fermion field, or a scalar field: an irreducible representation of every simple factor, and the charges. -/
@[ext] structure GField (A : I → Alg) (ι : Type) where
  rep : ∀ i, (A i).Rep
  y : ι → ℝ

namespace GField

/-- The number of components. -/
def comps (f : GField A ι) : ℕ := ∏ i, (A i).dim (f.rep i)

/-- The dimension under all simple factors except one. -/
noncomputable def rest (i : I) (f : GField A ι) : ℕ := ∏ j ∈ Finset.univ.erase i, (A j).dim (f.rep j)

/-- The cubic anomaly of the factor `i`. -/
noncomputable def cubicAt (i : I) (f : GField A ι) : ℤ := (A i).cubic (f.rep i) * f.rest i

/-- The index under the factor `i`. -/
noncomputable def indexAt (i : I) (f : GField A ι) : ℕ := (A i).index (f.rep i) * f.rest i

/-- The conjugate field. -/
def conj (f : GField A ι) : GField A ι := ⟨fun i => (A i).conj (f.rep i), fun k => -f.y k⟩

theorem comps_eq (i : I) (f : GField A ι) : f.comps = (A i).dim (f.rep i) * f.rest i :=
  (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm

theorem one_le_rest (i : I) (f : GField A ι) : 1 ≤ f.rest i := Finset.one_le_prod'' fun j => (A j).one_le_dim _ |>.trans' le_rfl

theorem one_le_comps (f : GField A ι) : 1 ≤ f.comps := Finset.one_le_prod'' fun j => (A j).one_le_dim _

end GField

/-- The classes of representations of the simple factors. -/
def conjClass (c : ∀ i, (A i).Rep) : ∀ i, (A i).Rep := fun i => (A i).conj (c i)

/-- Two fields can form an invariant pairing. -/
def GConj (f g : GField A ι) : Prop := g.rep = conjClass f.rep ∧ ∀ k, g.y k = -f.y k

/-- How often a representation of the simple factors occurs. -/
noncomputable def classes (M : Multiset (GField A ι)) (c : ∀ i, (A i).Rep) : ℕ := M.countP fun f => f.rep = c

/-- **Condition (H).** The simple factors distinguish the content from its conjugate. -/
def GHanded (M : Multiset (GField A ι)) : Prop := ∃ c, classes M c ≠ classes M (conjClass c)

/-- The cubic anomaly of every simple factor cancels. -/
def Cubic (M : Multiset (GField A ι)) : Prop := ∀ i, (M.map (GField.cubicAt i)).sum = 0

/-- The number of components of a content. -/
def gsz (M : Multiset (GField A ι)) : ℕ := (M.map GField.comps).sum

theorem gsz_cons (f : GField A ι) (M : Multiset (GField A ι)) : gsz (f ::ₘ M) = f.comps + gsz M := by simp [gsz]

theorem gsz_zero : gsz (0 : Multiset (GField A ι)) = 0 := rfl

theorem gsz_le {f : GField A ι} {M : Multiset (GField A ι)} (h : f ∈ M) : f.comps ≤ gsz M := by
  obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem h
  rw [gsz_cons]
  omega

theorem gsz_eq_zero {M : Multiset (GField A ι)} (h : gsz M = 0) : M = 0 := by
  by_contra hne
  obtain ⟨f, hf⟩ := Multiset.exists_mem_of_ne_zero hne
  have := gsz_le hf
  have := f.one_le_comps
  omega

theorem classes_cons (f : GField A ι) (M : Multiset (GField A ι)) (c : ∀ i, (A i).Rep) :
    classes (f ::ₘ M) c = classes M c + if f.rep = c then 1 else 0 := by
  rw [classes, Multiset.countP_cons]
  rfl

omit [Fintype I] in
theorem conjClass_conjClass (c : ∀ i, (A i).Rep) : conjClass (conjClass c) = c := funext fun i => (A i).conj_conj _

/-- A pair of fields that are conjugate under the simple factors does not matter for condition (H). -/
theorem ghanded_of_pair {f g : GField A ι} {M : Multiset (GField A ι)} (h : g.rep = conjClass f.rep) (hh : GHanded (f ::ₘ g ::ₘ M)) :
    GHanded M := by
  obtain ⟨c, hc⟩ := hh
  refine ⟨c, fun he => hc ?_⟩
  rw [classes_cons, classes_cons, classes_cons, classes_cons, he]
  have e1 : (f.rep = c) ↔ (g.rep = conjClass c) := by
    rw [h]
    exact ⟨fun h => by rw [h], fun h => by rw [← conjClass_conjClass f.rep, h, conjClass_conjClass]⟩
  have e2 : (g.rep = c) ↔ (f.rep = conjClass c) := by
    rw [h]
    exact ⟨fun h => by rw [← h, conjClass_conjClass], fun h => by rw [h, conjClass_conjClass]⟩
  simp only [e1, e2]
  omega

/-- If (H) holds, some field of the content has a representation `c` or its conjugate that is not equivalent to its conjugate under some
simple factor. -/
theorem ghanded_witness {M : Multiset (GField A ι)} (hh : GHanded M) :
    ∃ c i, (A i).conj (c i) ≠ c i ∧ classes M c ≠ classes M (conjClass c) ∧ ∃ f ∈ M, f.rep = c := by
  obtain ⟨c, hc⟩ := hh
  have key : ∀ c : ∀ i, (A i).Rep, classes M c ≠ classes M (conjClass c) → 0 < classes M c →
      ∃ c i, (A i).conj (c i) ≠ c i ∧ classes M c ≠ classes M (conjClass c) ∧ ∃ f ∈ M, f.rep = c := by
    intro c hc h0
    obtain ⟨f, hf, he⟩ := Multiset.countP_pos.1 h0
    have : ∃ i, (A i).conj (c i) ≠ c i := by
      by_contra hn
      push Not at hn
      exact hc (by rw [show conjClass c = c from funext hn])
    obtain ⟨i, hi⟩ := this
    exact ⟨c, i, hi, hc, f, hf, he⟩
  by_cases h0 : 0 < classes M c
  · exact key c hc h0
  · refine key (conjClass c) (by rw [conjClass_conjClass]; exact hc.symm) ?_
    omega

/-! ## A simple factor other than SU(3) -/

theorem cubicAt_real {i : I} {f : GField A ι} (h : (A i).conj (f.rep i) = f.rep i) : f.cubicAt i = 0 := by
  rw [GField.cubicAt, Alg.cubic_of_real h, zero_mul]

/-- For a simple factor other than SU(2) and SU(3), and a field with at most 9 components, the anomaly is at most a quarter of the
number of components. -/
theorem quarter_of_nine {i : I} {S : Other} (hi : A i = Alg.other S) {f : GField A ι} (h : f.comps ≤ 9) :
    -(f.comps : ℤ) ≤ 4 * f.cubicAt i ∧ 4 * f.cubicAt i ≤ f.comps := by
  have hr := f.one_le_rest i
  have hc := f.comps_eq i
  rw [GField.cubicAt]
  generalize f.rep i = r at hc
  generalize f.rest i = b at hr hc
  revert r
  rw [hi]
  intro r hc
  have hc : f.comps = S.dim r * b := hc
  show -(f.comps : ℤ) ≤ 4 * (S.cubic r * b) ∧ 4 * (S.cubic r * b) ≤ f.comps
  by_cases hreal : S.conj r = r
  · have : S.cubic r = 0 := by
      have := S.cubic_conj r
      rw [hreal] at this
      omega
    rw [this]
    constructor <;> simp
  · have hne : r ≠ S.one := fun h => hreal (by rw [h, S.conj_one])
    have h4 := S.four_le r hne
    have hle : S.dim r ≤ f.comps := by rw [hc]; exact Nat.le_mul_of_pos_right _ hr
    have h4b : 4 * b ≤ f.comps := by rw [hc]; exact Nat.mul_le_mul_right b h4
    rcases S.small r hreal (by omega) with (h1 | h1) | ⟨h1, -⟩
    · rw [h1]; constructor <;> omega
    · rw [h1]; constructor <;> omega
    · omega

theorem quarter_sum {i : I} {S : Other} (hi : A i = Alg.other S) : ∀ (M : Multiset (GField A ι)), gsz M ≤ 9 →
    -(gsz M : ℤ) ≤ 4 * (M.map (GField.cubicAt i)).sum ∧ 4 * (M.map (GField.cubicAt i)).sum ≤ gsz M := by
  intro M
  induction M using Multiset.induction_on with
  | empty => intro _; simp [gsz]
  | cons f M ih =>
    intro h
    rw [gsz_cons] at h
    have h1 := quarter_of_nine hi (f := f) (by omega)
    have h2 := ih (by omega)
    rw [Multiset.map_cons, Multiset.sum_cons, gsz_cons]
    push_cast
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **Another simple factor needs 15 components.** A content in which a representation with a complex representation of a simple factor other
than SU(3) occurs more or less often than its conjugate has at least 15 components. -/
theorem fifteen_of_other {M : Multiset (GField A ι)} (hcub : Cubic M) {c : ∀ i, (A i).Rep} {i : I} {S : Other} (hi : A i = Alg.other S)
    (hcomplex : (A i).conj (c i) ≠ c i) (hne : classes M c ≠ classes M (conjClass c)) (hf : ∃ f ∈ M, f.rep = c) : 15 ≤ gsz M := by
  by_contra hlt
  obtain ⟨f, hfM, rfl⟩ := hf
  obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hfM
  have hsum := hcub i
  rw [Multiset.map_cons, Multiset.sum_cons] at hsum
  rw [gsz_cons] at hlt
  have facts : ∀ g : GField A ι, (A i).conj (g.rep i) ≠ g.rep i → g.comps ≤ 14 →
      4 * g.rest i ≤ g.comps ∧ 1 ≤ g.rest i ∧ ((g.cubicAt i = g.rest i ∨ g.cubicAt i = -g.rest i) ∨
        (g.comps = 10 * g.rest i ∧ (g.cubicAt i = 8 * g.rest i ∨ g.cubicAt i = -(8 * g.rest i)))) := by
    intro g hg h14
    have hr := g.one_le_rest i
    have hc := g.comps_eq i
    rw [GField.cubicAt]
    generalize g.rep i = r at hc hg
    generalize g.rest i = b at hr hc
    revert r
    rw [hi]
    intro r hg hc
    have hc : g.comps = S.dim r * b := hc
    have hg : S.conj r ≠ r := hg
    have hne : r ≠ S.one := fun h => hg (by rw [h, S.conj_one])
    have h4 := S.four_le r hne
    have hle : S.dim r ≤ g.comps := by rw [hc]; exact Nat.le_mul_of_pos_right _ hr
    refine ⟨by rw [hc]; exact Nat.mul_le_mul_right b h4, hr, ?_⟩
    show ((S.cubic r * b = b ∨ S.cubic r * b = -b) ∨ (g.comps = 10 * b ∧ (S.cubic r * b = 8 * b ∨ S.cubic r * b = -(8 * b))))
    rcases S.small r hg (by omega) with (h1 | h1) | ⟨h0, h1 | h1⟩
    · left; left; rw [h1]; ring
    · left; right; rw [h1]; ring
    · right; exact ⟨by rw [hc, h0], Or.inl (by rw [h1])⟩
    · right; exact ⟨by rw [hc, h0], Or.inr (by rw [h1]; ring)⟩
  obtain ⟨f4, f1, fA⟩ := facts f hcomplex (by omega)
  -- the anomaly of `f` is ± its multiplicity, and the multiplicity is 1
  have hR9 : gsz R ≤ 9 ∨ (gsz R = 10 ∧ f.comps = 4 ∧ f.rest i = 1) := by omega
  have fA' : f.cubicAt i = f.rest i ∨ f.cubicAt i = -f.rest i := by
    rcases fA with h | ⟨h0, h⟩
    · exact h
    · have := quarter_sum hi R (by omega)
      rcases h with h | h <;> rw [h] at hsum <;> omega
  -- a second field with the opposite sign
  have hex : ∃ g ∈ R, (f.cubicAt i = f.rest i ∧ g.cubicAt i < 0) ∨ (f.cubicAt i = -f.rest i ∧ 0 < g.cubicAt i) := by
    by_contra hno
    push Not at hno
    rcases fA' with h | h
    · have : 0 ≤ (R.map (GField.cubicAt i)).sum := Multiset.sum_nonneg fun x hx => by
        obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.1 hx
        exact (hno g hg).1 h
      omega
    · have : 0 ≤ (R.map fun g => -g.cubicAt i).sum := Multiset.sum_nonneg fun x hx => by
        obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.1 hx
        have := (hno g hg).2 h
        omega
      have e : (R.map fun g => -g.cubicAt i).sum = -(R.map (GField.cubicAt i)).sum := by
        rw [← Multiset.sum_map_neg', Multiset.map_map]
        rfl
      omega
  obtain ⟨g, hgR, hsign⟩ := hex
  obtain ⟨T, rfl⟩ := Multiset.exists_cons_of_mem hgR
  rw [Multiset.map_cons, Multiset.sum_cons] at hsum
  rw [gsz_cons] at hlt hR9
  have hgc : (A i).conj (g.rep i) ≠ g.rep i := fun h => by
    have := cubicAt_real (ι := ι) h
    omega
  obtain ⟨g4, g1, gA⟩ := facts g hgc (by omega)
  have hT := quarter_sum hi T (by omega)
  have hb : f.rest i = 1 ∧ g.rest i = 1 ∧ f.cubicAt i + g.cubicAt i = 0 := by
    rcases gA with (h | h) | ⟨h0, h | h⟩ <;> rcases hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> omega
  obtain ⟨b1, b2, b3⟩ := hb
  -- the two fields are conjugate to each other
  have hpair : g.rep = conjClass f.rep := by
    have triv : ∀ h : GField A ι, h.rest i = 1 → ∀ j, j ≠ i → h.rep j = (A j).one := fun h h1 j hj => by
      have := (Finset.prod_eq_one_iff_of_one_le' (fun j _ => (A j).one_le_dim (h.rep j))).1 h1 j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
      exact Alg.eq_one_of_dim this
    funext j
    by_cases hj : j = i
    · subst hj
      have hcf := f.comps_eq j
      have hcg := g.comps_eq j
      have ef : f.cubicAt j = (A j).cubic (f.rep j) := by rw [GField.cubicAt, b1]; simp
      have eg : g.cubicAt j = (A j).cubic (g.rep j) := by rw [GField.cubicAt, b2]; simp
      rw [ef, eg] at b3
      rw [b1, mul_one] at hcf
      rw [b2, mul_one] at hcg
      have h14 : (A j).dim (f.rep j) + (A j).dim (g.rep j) ≤ 14 := by omega
      exact Alg.partner hi _ _ hcomplex hgc h14 b3
    · show g.rep j = (A j).conj (f.rep j)
      rw [triv g b2 j hj, triv f b1 j hj, Alg.conj_one]
  -- nothing else is complex under this factor
  have hrestT : ∀ h ∈ T, (A i).conj (h.rep i) = h.rep i := by
    intro h hh
    by_contra hc
    obtain ⟨U, rfl⟩ := Multiset.exists_cons_of_mem hh
    rw [gsz_cons] at hlt
    obtain ⟨h4, h1, hA⟩ := facts h hc (by omega)
    have hU := quarter_sum hi U (by omega)
    rw [Multiset.map_cons, Multiset.sum_cons] at hsum
    rcases hA with (h | h) | ⟨h0, h | h⟩ <;> omega
  have zero : ∀ c : ∀ i, (A i).Rep, (A i).conj (c i) ≠ c i → classes T c = 0 := fun c hc => by
    rw [classes, Multiset.countP_eq_zero]
    intro h hh he
    exact hc (by rw [← he]; exact hrestT h hh)
  have hcc : (A i).conj (conjClass f.rep i) ≠ conjClass f.rep i := fun h => hcomplex (by
    have : (A i).conj ((A i).conj (f.rep i)) = (A i).conj (f.rep i) := h
    rw [Alg.conj_conj] at this
    exact this.symm)
  refine hne ?_
  rw [classes_cons, classes_cons, classes_cons, classes_cons, zero _ hcomplex, zero _ hcc, hpair]
  have hdiff : f.rep ≠ conjClass f.rep := fun h => hcomplex (congrFun h i).symm
  simp [hdiff, hdiff.symm]

end Paper2
