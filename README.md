# Coherent information of platypus channels: exact additivity and the one-qutrit-environment bound

Lean artifact accompanying research by John Tripodo. Apache-2.0.

## Statements and scope

- **Part I:** For every finite tensor product of original qubit-environment Platypus channels, for arbitrary independent biases in the closed unit interval, the one-shot coherent-information maximum equals the sum of the one-use maxima. Declaration: `AllParameterPlatypus.max_coherent_information_nats`.
- **Part II:** For **one unrestricted M4 with any finite family of biased qubit Platypus channels, one-shot**, the supremum of coherent information (nats) over all complex joint PSD trace-one inputs is at least the sum of the one-use optima, and at most that sum plus the manuscript's exact universal integral E. The product baseline is attained by an explicit product input. Declaration: `PlatypusV2.M4LiteralIntegralHeadline.platypus_v2_nearadd_manuscript_withProduct`.
- For the same full input domain, the excess in bits, (mixedValue − baseline)/ln 2, is strictly less than 1/500 = 0.002. Declaration: `PlatypusV2.M4LiteralIntegralHeadline.platypus_v2_mixed_excess_lt_point002_bits`. The literal integral itself also satisfies E < ln(2)/500.

Closed normalized qubit biases p in [1/2,1] include the endpoints; the finite family may be empty. The original bias labeling is interchangeable by swapping the two qubit environment labels. This is **not M4's quantum capacity, weak additivity, exact mixed additivity, or a result for two or more unrestricted M4 factors**. Other written/scoped results in the manuscript are outside these registered targets. The preceding Part I operational proof is in the [original artifact](https://github.com/jjtripodo-lgtm/heterogeneous-platypus-capacity/tree/5043147beea571e7839947584fd59ca8641de175), not a claim about M4.

## Exact protected Lean endpoints (statements)

```lean
theorem AllParameterPlatypus.max_coherent_information_nats {n : ℕ} (s : Fin n → ℝ)
    (hs : ∀ i, s i ∈ Set.Icc (0:ℝ) 1) :
    IsGreatest (Set.range (coherentNats s))
      (∑ i, Real.log (C (max (s i) (1-s i))))
```

In the `PlatypusV2.M4LiteralIntegralHeadline` namespace, for a finite decidable index type `I`:

```lean
theorem platypus_v2_nearadd_manuscript_withProduct
    (p : I → ℝ) (hp : ∀ i, p i ∈ Icc (1/2:ℝ) 1) :
    baseline p ≤ mixedValue p ∧ mixedValue p ≤ baseline p + E ∧
    0 ≤ E ∧ E < (1561/1000000:ℝ) ∧ E/Real.log 2 < (113/50000:ℝ) ∧
    (∃ q : Option I → ℝ, ∃ hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1,
       (alignedProduct q leading).trace = 1 ∧
       coherent (reset p) (alignedProduct q leading) (alignedProduct_psd q leading hq) =
         baseline p)

theorem platypus_v2_mixed_excess_lt_point002_bits
    (p : I → ℝ) (hp : ∀ i, p i ∈ Set.Icc (1/2:ℝ) 1) :
    (mixedValue p - baseline p) / Real.log 2 < (1:ℝ)/500
```

The first mixed declaration retains the original written certificate's numerical conjuncts; the second is the stronger headline bound. The companion integral proof also supplies the stronger inequality for E itself.

## Manuscript definitions and Lean crosswalk

| Paper concept | Lean name | File / lines |
|---|---|---|
| M4 and Np reset probabilities | Site, siteProb, reset | PlatypusV2/M4NativeMixedPinch.lean:18–37 |
| Stinespring local basis and coefficient | In, Env, Recv, amp | PlatypusV2/PlanePhysicalFlags.lean:18–28 |
| Tensor isometry and complementary channel | tensorAmp, tensorV, tensorEnv | PlatypusV2/PlanePhysicalFlags.lean:109–142 |
| Receiver channel | tensorRecv | PlatypusV2/PlanePhysicalReceiver.lean:56–58 |
| Physical isometry identity | mixed_tensor_isometry | PlatypusV2/M4NativeMixedIsometry.lean:44–45 |
| Entropy and coherent information in nats | entropy, coherent | PlatypusV2/TriangleMatrixEntropy.lean:59–60; PlatypusV2/PlanePhysicalPinch.lean:63–65 |
| Q¹ over unrestricted complex joint density matrices | MixedDensity, mixedValue | PlatypusV2/M4NearAddRange.lean:12–18 |
| C(p), plastic root, literal defect, product baseline | scalarCapacityValue, R0, E, baseline | PlatBiasedEndpoint.lean:19–43; PlatypusV2/M4LiteralIntegralProductCore.lean:23–34 |
| Explicit attaining product and both mixed endpoints | platypus_v2_nearadd_manuscript_withProduct, platypus_v2_mixed_excess_lt_point002_bits | PlatypusV2/M4LiteralFinalLink.lean:108–136 |

The singled-out site has active space Fin 3 and uniform reset probability 1/3. Other sites have active space Bool with probabilities p and 1−p. The tensor input has no separability or rank condition. In Lean mixedValue uses a supremum; finite-dimensional compactness and entropy continuity identify it with the manuscript maximum.

## Reproduce

Pin: Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 (`lake-manifest.json`).

```sh
lake exe cache get
lake --wfail --fail-fast --no-ansi build PlatypusV2.M4MixedRelease
lake --wfail --fail-fast --no-ansi build Solution
```

The independent Challenge module has only the three explicit headline statement holes. The Comparator also checks two supporting existence lemmas, `PlatypusV2.M4ScalarMaximum.exists_plastic_root` and `PlatypusV2.M4QutritProfile.qutritCoord_exists`, so that proof witnesses used in the definitions are compared by statement and replayed. The channel definitions, headline statements, finite-family domain and bounds are unchanged. Explicit numeral-proof witnesses and the leading-site recursor make the interface independent of module-local elaborator caches; the Solution uses actual proofs without such holes. The proof target prints the axiom audit. The checked allowed set is `propext`, `Classical.choice`, `Quot.sound`. No additional mathematical axiom is assumed. No human peer review or novelty determination is claimed.

## Recorded Solution axiom audit

```text
Solution.lean:98:0: 'AllParameterPlatypus.max_coherent_information_nats' depends on axioms: [propext, Classical.choice, Quot.sound]
Solution.lean:99:0: 'PlatypusV2.M4LiteralIntegralHeadline.platypus_v2_nearadd_manuscript_withProduct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Solution.lean:100:0: 'PlatypusV2.M4LiteralIntegralHeadline.platypus_v2_mixed_excess_lt_point002_bits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Attribution

The original Platypus family is due to Leditzky, Leung, Siddhu, Smith and Smolin. The distinct-reset two-factor conclusion is credited to Alhejji's theorem and adaptation of Proposition 4.4 (arXiv:2410.18254); the manuscript separately credits the reported OpenRSI D14 overlap, not a priority claim. AI systems contributed substantially to development, exposition, proofs, and Lean checks under John Tripodo's research direction. No human verification of the proofs is claimed.
