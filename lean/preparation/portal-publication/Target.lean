import Mathlib

open Matrix Finset
open scoped BigOperators Matrix ComplexOrder

/- Definitions adapted from TrureTuring (Apache-2.0), D5/S3/Quantum/Entanglement/AbsolutePPT/HildebrandNegativeIndexRefutation.lean
   at 1161e97e2525bf5f234321685d4420c8c52f30a4, and its dependencies for pair types and eigenvalue counts. -/

abbrev ChenKlcoHildebrand.UT (d : ℕ) :=
  {p : Fin d × Fin d // p.1 ≤ p.2}

abbrev ChenKlcoHildebrand.PositiveIndex (d : ℕ) :=
  {p : Fin d × Fin d // p.1 < p.2}

abbrev ChenKlcoHildebrand.PlusOrdering (d : ℕ) :=
  ChenKlcoHildebrand.UT d ≃ Fin (Fintype.card (ChenKlcoHildebrand.UT d))

abbrev ChenKlcoHildebrand.MinusOrdering (d : ℕ) :=
  ChenKlcoHildebrand.PositiveIndex d ≃ Fin (Fintype.card (ChenKlcoHildebrand.PositiveIndex d))

def ChenKlcoHildebrand.minusToPlus {d : ℕ} (p : ChenKlcoHildebrand.PositiveIndex d) : ChenKlcoHildebrand.UT d :=
  ⟨p.1, p.2.le⟩

def ChenKlcoHildebrand.Compatible {d : ℕ}
    (sigmaP : ChenKlcoHildebrand.PlusOrdering d) (sigmaM : ChenKlcoHildebrand.MinusOrdering d)
    (x : Fin d → ℝ) : Prop :=
  (∀ p q : ChenKlcoHildebrand.UT d,
    sigmaP p < sigmaP q →
      x q.1.1 * x q.1.2 ≤ x p.1.1 * x p.1.2) ∧
  (∀ p q : ChenKlcoHildebrand.PositiveIndex d,
    sigmaP (ChenKlcoHildebrand.minusToPlus p) < sigmaP (ChenKlcoHildebrand.minusToPlus q) →
      sigmaM p < sigmaM q)

def ChenKlcoHildebrand.Admissible {d : ℕ}
    (sigmaP : ChenKlcoHildebrand.PlusOrdering d) (sigmaM : ChenKlcoHildebrand.MinusOrdering d) : Prop :=
  ∃ x : Fin d → ℝ,
    StrictAnti x ∧
    (∀ i, 0 < x i) ∧
    ChenKlcoHildebrand.Compatible sigmaP sigmaM x

noncomputable def ChenKlcoHildebrand.plusIndex {d : ℕ}
    (r : Fin (Fintype.card (ChenKlcoHildebrand.UT d))) : Fin (d * d) :=
  (Fin.castLE
    (by
      simpa only [ChenKlcoHildebrand.UT, Fintype.card_prod, Fintype.card_fin] using
        (Fintype.card_subtype_le
          (fun p : Fin d × Fin d => p.1 ≤ p.2)))
    r).rev

noncomputable def ChenKlcoHildebrand.minusIndex {d : ℕ}
    (r : Fin (Fintype.card (ChenKlcoHildebrand.PositiveIndex d))) : Fin (d * d) :=
  Fin.castLE
    (by
      simpa only [ChenKlcoHildebrand.PositiveIndex, Fintype.card_prod, Fintype.card_fin] using
        (Fintype.card_subtype_le
          (fun p : Fin d × Fin d => p.1 < p.2)))
    r

noncomputable def ChenKlcoHildebrand.hildebrandArray (d : ℕ)
    (lam : Fin (d * d) → ℝ)
    (sigmaP : ChenKlcoHildebrand.PlusOrdering d) (sigmaM : ChenKlcoHildebrand.MinusOrdering d) :
    Matrix (Fin d) (Fin d) ℂ :=
  fun i j =>
    if hij : i ≤ j then
      (lam (ChenKlcoHildebrand.plusIndex (sigmaP ⟨(i, j), hij⟩)) : ℂ)
    else
      -(lam (ChenKlcoHildebrand.minusIndex
        (sigmaM ⟨(j, i), lt_of_not_ge hij⟩)) : ℂ)

noncomputable def ChenKlcoHildebrand.hildebrandMatrix (d : ℕ)
    (lam : Fin (d * d) → ℝ)
    (sigmaP : ChenKlcoHildebrand.PlusOrdering d) (sigmaM : ChenKlcoHildebrand.MinusOrdering d) :
    Matrix (Fin d) (Fin d) ℂ :=
  let A := ChenKlcoHildebrand.hildebrandArray d lam sigmaP sigmaM
  A + Aᴴ

theorem ChenKlcoHildebrand.hildebrandMatrix_isHermitian (d : ℕ)
    (lam : Fin (d * d) → ℝ)
    (sigmaP : ChenKlcoHildebrand.PlusOrdering d) (sigmaM : ChenKlcoHildebrand.MinusOrdering d) :
    (ChenKlcoHildebrand.hildebrandMatrix d lam sigmaP sigmaM).IsHermitian :=
  Matrix.isHermitian_add_transpose_self
    (ChenKlcoHildebrand.hildebrandArray d lam sigmaP sigmaM)

def ChenKlcoHildebrand.OrderedSpectrum (d : ℕ)
    (lam : Fin (d * d) → ℝ) : Prop :=
  Antitone lam ∧
  (∀ i, 0 ≤ lam i) ∧
  (∑ i, lam i) = 1

noncomputable def ChenKlcoHildebrand.negIndex {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) : ℕ :=
  Finset.card (Finset.univ.filter (fun i : Fin d => hA.eigenvalues i < 0))

def wishpool_target_prop : Prop :=
  ∀ d : ℕ, 3 < d →
    ∀ lam : Fin (d * d) → ℝ,
      ChenKlcoHildebrand.OrderedSpectrum d lam →
      ∀ (sigmaP : ChenKlcoHildebrand.PlusOrdering d) (sigmaM : ChenKlcoHildebrand.MinusOrdering d),
        ChenKlcoHildebrand.Admissible sigmaP sigmaM →
        ChenKlcoHildebrand.negIndex
          (ChenKlcoHildebrand.hildebrandMatrix_isHermitian d lam sigmaP sigmaM) ≤ 1
