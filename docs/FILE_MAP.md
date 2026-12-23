# File Map
Auto-generated: 2026-03-28

Снимок на 28.03.2026. Нынешний перечень файлов — `docs/database/INDEX.md`.

**Total: 1283 files, 19148 Qed, 0 Admitted**

## Architecture_of_Reasoning (6 files, 117 Qed)

| File | Qed | Description |
|------|-----|-------------|
| AI_FallacyDetector.v | 13 |  |
| Architecture_of_Reasoning.v | 17 |  |
| CompleteFallacyTaxonomy.v | 19 |  |
| DomainViolations_Complete.v | 17 |  |
| ERR_Fallacies.v | 22 |  |
| ParadoxDissolution.v | 29 |  |

## src (76 files, 1649 Qed)

| File | Qed | Description |
|------|-----|-------------|
| AIInterface.v | 10 |  |
| Archimedean_ERR.v | 14 |  |
| CauchyReal.v | 19 |  |
| CoinductiveSystems.v | 16 |  |
| Completeness.v | 24 |  |
| ConstitutionChecking.v | 16 |  |
| Conversion.v | 16 |  |
| Countability_Q.v | 17 |  |
| Demo.v | 0 |  |
| DependentSystems.v | 25 |  |
| DiagonalArgument_ERR.v | 42 |  |
| Differentiation.v | 18 |  |
| DomainTypes.v | 20 |  |
| DomainValidation.v | 32 |  |
| ERR_Categorical.v | 24 | Systems as objects of Sys(L), elements as images under the E |
| EVT_ERR.v | 36 |  |
| EVT_idx.v | 26 |  |
| ErasureTheory.v | 16 |  |
| Evaluator.v | 20 |  |
| Expressions.v | 28 |  |
| Extraction.v | 0 |  |
| FixedPoint.v | 20 |  |
| FormationRules.v | 18 |  |
| GradientDescent.v | 18 |  |
| HeineBorel_ERR.v | 25 |  |
| IVT_CauchyReal.v | 8 |  |
| IVT_ERR.v | 23 |  |
| InductiveSystems.v | 26 |  |
| InfoLayer.v | 17 |  |
| IntegralApplications.v | 19 |  |
| IntensionalIdentity.v | 11 |  |
| Judgments.v | 23 |  |
| L5Resolution.v | 18 |  |
| LevelAdjunction.v | 25 | Systems at levels L and LS L, morphisms between them |
| LevelFunctors.v | 27 | Systems at different levels, cross-level mappings |
| LinearAlgebra.v | 22 |  |
| MeanValueTheorem.v | 18 |  |
| Measure.v | 15 |  |
| MonotoneConvergence.v | 15 |  |
| PInterval_CROWN.v | 25 |  |
| PhaseA_Examples.v | 11 |  |
| PipelineExtraction.v | 7 |  |
| PipelineSemantics.v | 17 |  |
| PowerSeries.v | 19 |  |
| Probability.v | 12 |  |
| ProcessContinuumHypothesis.v | 41 | Binary processes (Cantor space 2^N)                          |
| ProcessDiagonal.v | 20 | Enumerations (nat -> BinProcess) and diagonal processes      |
| ProcessGeneral.v | 16 |  |
| ProcessTypes.v | 29 | BinProcess (nat -> bool), binary sequences in Cantor space   |
| Progress.v | 17 |  |
| RealField.v | 17 |  |
| ReasoningConvergence.v | 19 |  |
| Reduction.v | 25 |  |
| RiemannIntegration.v | 18 |  |
| Roles.v | 30 | natural numbers |
| RoundingSafety.v | 13 |  |
| SchroederBernstein_ERR.v | 16 |  |
| SeriesConvergence.v | 22 |  |
| ShrinkingIntervals_ERR.v | 167 |  |
| SoftmaxProbability.v | 14 |  |
| Soundness.v | 22 |  |
| SubjectReduction.v | 17 |  |
| Subtyping.v | 20 |  |
| SystemCategory.v | 29 | Systems at level L (objects), SystemMorphisms (arrows) |
| SystemMorphism.v | 17 |  |
| TaylorSeries.v | 18 |  |
| TernaryRepresentation_ERR.v | 54 |  |
| TheoryOfSystems_Core_ERR.v | 36 |  |
| ToS_Axioms.v | 2 |  |
| ToS_Lang_Extraction.v | 8 |  |
| TypeChecker.v | 26 |  |
| TypeSafety.v | 13 |  |
| Typing_Expr.v | 22 |  |
| UniformConvergence.v | 20 |  |
| UniversePolymorphism.v | 23 |  |

## src/analysis (4 files, 102 Qed)

| File | Qed | Description |
|------|-----|-------------|
| BolzanoWeierstrass.v | 26 | sequence terms, interval endpoints |
| FTC.v | 28 | functions, derivatives, integrals, Lipschitz constants       |
| HeineBorelComplete.v | 28 | epsilon-nets, covers, intervals |
| ImplicitFunction.v | 20 | function f, damping lambda, iterates |

## src/experimental (12 files, 337 Qed)

| File | Qed | Description |
|------|-----|-------------|
| AbelRegularization.v | 23 |  |
| AtomicSynthesis.v | 5 | H, He, Li atoms on lattice |
| BernoulliNumbers.v | 34 |  |
| CasimirProcess.v | 33 |  |
| CoulombFull3D.v | 50 |  |
| CoulombTower.v | 42 |  |
| HeliumLattice.v | 11 | He atom (Z=2, 2 electrons), diagonal Hamiltonian |
| LambShiftTower.v | 42 |  |
| LithiumLattice.v | 7 | Li atom (Z=3, 3 electrons), Slater screening |
| TwoParticleLattice.v | 14 | two-particle configurations, flatten index, potentials |
| VacuumEnergy.v | 44 |  |
| ZetaNegative.v | 32 |  |

## src/extraction (3 files, 47 Qed)

| File | Qed | Description |
|------|-----|-------------|
| GapCertificate.v | 13 | cert_implies_positive, cert_improves, cert_precision, try_ce |
| GapCompute.v | 25 | compute_gap, compute_error_bound, GapCertificate, try_certif |
| GapExtraction.v | 9 | gap_calculator, certified_gap, extraction directives |

## src/foundation (62 files, 859 Qed)

| File | Qed | Description |
|------|-----|-------------|
| AnomalyExhaustive.v | 10 | check_anomaly, alt_test_*, sm_unique_among_tested |
| AnomalySystematic.v | 17 | cubic_after_linear, systematic test of Z/6 charges |
| ArrowFromDistinction.v | 16 | arrow of time, irreversibility, entropy increase |
| AsymmetricDistinction.v | 17 | swap_distinction, mark/unmark, distinction_direction |
| AsymptoticFreedomBound.v | 17 | af_condition, N_strong_is_3, af generation bounds |
| BaryonFromFoundation.v | 14 | jarlskog_estimate, eta_estimate, baryon asymmetry chain |
| Binarity.v | 17 |  |
| BinarityRelativitySynthesis.v | 9 |  |
| BornRuleFromProcess.v | 12 | inner_K, norm_sq_K, born_prob_K, basis states |
| CausalCone.v | 9 |  |
| ChiralAnomalyUniqueness.v | 16 | general_321_content, linear/cubic conditions, charge quantiz |
| ChiralityFromL2.v | 17 | has_unpaired_charge, sm_is_chiral_strong, vectorlike_not_chi |
| CombinatorialGrowth.v | 13 |  |
| CreationSynthesis.v | 9 |  |
| DepthThreeNecessity.v | 15 | depth_sufficient_for_matter, depth_bounded_by_terminal |
| Distinction.v | 20 | Distinction record, positive/negative, boundary |
| DistinctionProcess.v | 17 | distinction_sharpness, coherence_decay, measurement_complete |
| DistinctionRepetition.v | 20 | repeats_at, no_repetition, is_minimal_nd, uniqueness_321 |
| ERRComputationBridge.v | 9 | err_drives_all, observable_count, bridge_chain |
| ERRFromDistinction.v | 17 | Elements, Roles, Rules as three aspects of distinction |
| ERRWilsonBridge.v | 18 | cos_approx, err_action, wilson_action, bridge theorems |
| EnergyFromContent.v | 20 |  |
| EnergySynthesis.v | 11 |  |
| EntropyExact.v | 14 |  |
| EtaFromLattice.v | 13 | cp_phase_exists, jarlskog_estimate, eta_from_jarlskog |
| GaugeFromDistinctionSynthesis.v | 10 | sm_gauge_from_distinction, uniqueness argument |
| GenerationsFromL4.v | 12 | has_cp_violation, min_generations_for_cp |
| GenerationsSynthesis.v | 7 | three_generations_derived, complete chain |
| IndivisibleDistinction.v | 18 | all_four_necessary, distinction_indivisible, quantization_fr |
| L5_Arrow.v | 13 |  |
| L5_Conservation.v | 24 |  |
| L5_CoreSynthesis.v | 15 |  |
| L5_NatFromHierarchy.v | 15 |  |
| L5_PhasesSynthesis.v | 8 |  |
| L5_Preservation.v | 23 |  |
| L5_RGConnection.v | 15 |  |
| L5_ResolutionGeneral.v | 12 |  |
| L5_StructurePreservation.v | 15 |  |
| LambdaPrediction.v | 11 | lambda_at_K, lambda scaling, CC prediction |
| LawsFromDistinction.v | 21 | L1-L5 as structural properties of Distinction |
| LogicalAtom.v | 13 | logical_atom, atom_is_minimum, atom_unsplittable |
| MatterAsymmetry.v | 10 | matter/antimatter asymmetry parameter eta |
| MeasurementSynthesis.v | 8 | measurement_unified, quantum_classical_bridge |
| NestedDistinction.v | 17 | NestedDistinction, depth, roles_at, decomposition |
| NontrivialDepth.v | 13 | su_generators, nontrivial_group, depth constraints |
| ObserverFoundation.v | 14 | Observer, ObsState, observe, has, self_witness |
| ObserverSynthesis.v | 8 | grand theorem |
| PiRational.v | 10 | pi_7, pi_113, beta_0 comparison |
| PrimalityOfOne.v | 15 | ToS_nat, primality of 1, distinction-based counting |
| PrinciplesFromLaws.v | 20 | P1 (hierarchy), P2 (criterion precedence), P3 (identity), P4 |
| QuantizationSynthesis.v | 5 | logical_quantization, quantization_chain |
| RelativityFoundation.v | 14 |  |
| SMUniqueness.v | 10 | standard_model_derived, sm_parameter_reduction, sm_what_rema |
| StabilityDimensionSynthesis.v | 3 | tier3_synthesis, derivation_chain |
| StableDimension.v | 17 | stable_orbits, min_dim_for_SU2, D_spacetime_derived |
| TimeFromObservation.v | 12 | moment, before_time, first_obs, arrow |
| TwoMechanisms.v | 18 |  |
| VacuumFromTransfer.v | 8 | E_vac_transfer, lambda_from_transfer |
| VacuumNecessity.v | 15 | vacuum energy process, cosmological "constant" |
| VoidInexhaustible.v | 13 |  |
| VoidLogicDuality.v | 20 |  |
| VoidLogicSynthesis.v | 10 |  |

## src/gauge (114 files, 2176 Qed)

| File | Qed | Description |
|------|-----|-------------|
| Block3D.v | 15 |  |
| BlockDiagonal2D.v | 26 |  |
| CharacterTransfer.v | 21 | Bessel partial sums, transfer eigenvalues t_j, diagonality |
| ClebschGordan.v | 37 | CG selection rules, coupling coefficients, spatial energy |
| ClusterProof.v | 23 | matrix_corr, cluster_property_proved, decay_rate |
| CombinedTransfer3D.v | 24 | combined eigenvalue, spatial suppression, gap decomposition |
| ConfinementCorrection.v | 19 |  |
| Continuum3DSynthesis.v | 9 |  |
| ContinuumCharacter.v | 24 | Bessel ratio bounds, RG scaling, continuum gap |
| ContinuumCovariance.v | 22 | SO(4) restoration, all OS axioms in continuum, quantitative  |
| ContinuumGap.v | 22 | physical mass, RG invariance, mass bounds, 3+1D mass |
| ContinuumGap2D.v | 13 |  |
| ContinuumMatrix2D.v | 22 |  |
| ContinuumOperator.v | 24 |  |
| ContinuumSynthesis.v | 11 |  |
| CorrelationProof.v | 24 | full_correlation, correlation_ratio, os1_analytic_proved, os |
| CosineAction.v | 22 |  |
| Coupled2D.v | 20 |  |
| Coupled3D.v | 19 |  |
| CovarianceProof.v | 13 | time_shift_invariant, time_reversal, covariance_from_ratio |
| DimensionLadder.v | 10 |  |
| DomainWalls.v | 37 |  |
| EigenAnalysis2D.v | 16 |  |
| ExactEigenvalues.v | 23 |  |
| ExactMassGap.v | 28 | gap computation, Bessel ratio bounds, β-universality |
| ExactRGProcess.v | 18 |  |
| ExtendedAction.v | 26 |  |
| ExtendedAction7.v | 12 |  |
| ExtendedInterval.v | 28 |  |
| FormalAnalytic.v | 15 | is_lattice_analytic, is_rational_function, os1_formal |
| FormalSO4.v | 9 | is_SO4_invariant, depends_only_on_distance, os3_formal |
| FormalTempered.v | 11 | is_tempered, is_schwartz_lattice, os2_formal |
| Gap2D.v | 18 |  |
| Gap3D.v | 14 |  |
| GapBound.v | 17 |  |
| GapDecayRate.v | 22 |  |
| GapMatching.v | 21 |  |
| GapRatio.v | 36 | gap ratio r=t₁/t₀, RG contraction r→r², convergence to 0 |
| GaugeField.v | 18 |  |
| GaugeSynthesis.v | 11 |  |
| GlobalMassGap.v | 18 |  |
| HigherOrderRG.v | 24 |  |
| HilbertConstruction.v | 18 | WightmanQFT, wqft_at_1, wqft_at_2, wightman_mass_gap |
| InstantonEnhanced.v | 16 |  |
| IrrelevantOperators.v | 24 | lattice artifact size, eigenvalue artifact, anisotropy, clas |
| KDependence.v | 32 |  |
| LargerLattice.v | 29 |  |
| Lattice3D.v | 13 | site3d, num_sites_3d, num_links_3d, num_plaquettes_3d |
| Lattice3DSynthesis.v | 5 | su3_3d_complete |
| LatticeCorrelations.v | 21 | two-point function, n-point function, partition function |
| LatticeOS1_Analyticity.v | 19 | polynomial correlations, Taylor convergence, analyticity |
| LatticeOS2_Regularity.v | 15 | boundedness, exponential decay, Schwartz class |
| LatticeOS3_Covariance.v | 16 | time translation, time reversal, spatial rotation |
| LatticeRG.v | 29 | RG eigenvalue squaring, β-function, lattice spacing, process |
| LatticeStructure.v | 23 |  |
| MassGapBound.v | 13 |  |
| MassGapProcess.v | 12 |  |
| MillenniumSynthesis.v | 13 |  |
| NonlinearRG.v | 36 |  |
| NonperturbativeGap.v | 12 |  |
| PerturbationRG.v | 18 |  |
| PhaseB_Synthesis.v | 17 | LatticeQFT, yang_mills_lattice_gap_PROVED |
| ProcessMassGap.v | 44 | Q_process, has_process_mass_gap, su2_gap_process |
| ProofClosure.v | 18 | yang_mills_mass_gap_FINAL, all_nine_gaps, yang_mills_one_lin |
| RGContraction.v | 24 | artifact at step n, β growth, double contraction, process co |
| RGConvergence.v | 13 |  |
| RGFlow.v | 23 |  |
| ReflectionPositiveProof.v | 29 | rp_inner_matrix, hamiltonian_energy_matrix, matrix_energy_ga |
| ReflectionPositivity.v | 28 | RP inner product, positive definiteness, OS axioms, Hilbert  |
| SU2Characters.v | 38 | Chebyshev U_n, SU(2) characters χ_j, Haar orthogonality |
| SU2Group.v | 30 |  |
| SU2Lattice.v | 20 |  |
| SU2Synthesis.v | 13 |  |
| SU2TransferMatrix.v | 19 |  |
| SU3AsymptoticFreedom.v | 11 | su3_beta0, su3_effective_beta |
| SU3Characters.v | 12 | chi_fund_approx, t_trivial_su3, t_fund_su3, t_adj_su3 |
| SU3ContinuumLimit.v | 8 | sigma scaling, continuum comparison |
| SU3Glueball.v | 10 | glueball_mass_su3, mass_ratio_su3 |
| SU3GrandSynthesis.v | 6 | su3_grand_synthesis |
| SU3Lattice3D.v | 12 | su3_spatial_penalty, su3_combined, gap_su3_3d |
| SU3ObservablesSynthesis.v | 6 | su3_observables_complete |
| SU3Representations.v | 18 | su3_dim, su3_casimir, fundamental/adjoint/decuplet |
| SU3StringTension.v | 10 | sigma_su3_strong, sigma comparison |
| SU3Synthesis.v | 5 | su3_rep_complete |
| SU3Transfer.v | 13 | Z_su3_approx, plaquette_su3, gap_su3 |
| SpatialHamiltonian.v | 26 | spatial Hamiltonian H, tridiagonality, diagonal dominance |
| SpectralBound.v | 22 |  |
| SpectralGapCorrect.v | 28 | spectral_gap, gap_pos_1/2/3/4, spectral_gap_pos_all_rational |
| StripSpectrum.v | 25 |  |
| StripSynthesis.v | 21 |  |
| StripTransfer.v | 33 |  |
| StrongCoupling.v | 21 |  |
| Synthesis2D.v | 10 |  |
| TensorGapBound.v | 14 |  |
| ThermodynamicLimit.v | 20 |  |
| TopologicalObstruction.v | 12 |  |
| Transfer3x3.v | 17 | lambda2, Z_3x3, sector_plaquette, plaquette_3x3, gap_3x3 |
| TransferMatrix.v | 23 |  |
| TransferMatrixProof.v | 32 | transfer_mat, matrix_mass_gap, rp_inner_product |
| TridiagonalGap.v | 18 | Gershgorin bounds, perturbation analysis, gap survival |
| UniversalityClass.v | 17 | universality class, fixed point, SO(4) at fixed point |
| WallBreachSynthesis.v | 14 |  |
| WallTheorem.v | 12 |  |
| WightmanReconstruction.v | 23 | Hilbert space, Hamiltonian, vacuum, field operators, Wightma |
| WilsonAction.v | 13 |  |
| YM3DComplete.v | 16 | 3+1D mass gap theorem, dimension ladder, millennium update |
| YMLevel4Complete.v | 25 | continuum mass gap, RG invariance, RP, OS axioms |
| YMLevel5Complete.v | 15 | OS1-OS5, Wightman axioms, 7/7 Clay requirements |
| YMWallBreach.v | 19 | wall breach theorem, three millennium comparison, achievemen |
| YangMillsComplete.v | 13 | complete proof chain, key inequality, Clay comparison, final |
| YangMillsCorrected.v | 23 | yang_mills_CORRECTED, corrected_gap_all, key_arithmetic_fact |
| YangMillsFinal.v | 8 |  |
| YangMillsProcess.v | 12 | process mass gap, spectral gap, two readings of mass gap |
| YangMillsSealed.v | 11 | yang_mills_SEALED, os1/2/3_verified |

## src/linalg (6 files, 130 Qed)

| File | Qed | Description |
|------|-----|-------------|
| EigenvalueSynthesis.v | 15 |  |
| EigenvalueTheory.v | 24 |  |
| GershgorinDiscs.v | 19 |  |
| IonizationThreshold.v | 22 |  |
| MatrixOps.v | 32 |  |
| PowerMethod.v | 18 |  |

## src/navier_stokes (34 files, 869 Qed)

| File | Qed | Description |
|------|-----|-------------|
| AttackSynthesis.v | 33 | three attack results, robustness analysis, gap formulation   |
| BKMCriterion.v | 18 | blowup definition, BKM integral, bootstrap chain             |
| ClassicalRegularity.v | 30 | Sobolev embedding, Serrin condition, uniqueness, Clay        |
| ConcentrationBound.v | 20 | concentration, worst-case forcing, uniform bound             |
| Depletion.v | 15 | alignment, depletion factor, helicity, conditional bound     |
| EnergyConstraint.v | 20 | E-Ω-P triangle, Cauchy-Schwarz Ω²≤EP, hyperpalinstrophy    * |
| EnergyEstimate.v | 25 |  |
| EnstrophyConvergence.v | 26 | enstrophy tail, Cauchy property, bootstrap regularity        |
| EnstrophyProduction.v | 17 | stretching bounds, interpolation, enstrophy ODE              |
| FatouRegularity.v | 23 | integrated enstrophy, Fatou, Markov, measure zero            |
| FiniteDifference.v | 41 |  |
| FrequencySplit.v | 20 | low/high enstrophy, mode cutoff M, viscous damping           |
| FullRegularity.v | 25 | regularity theorem, comparison, general data, Millennium     |
| GalerkinConvergence.v | 35 | weak formulation, linear/nonlinear convergence, limit        |
| GalerkinSystem.v | 29 |  |
| GridFunction.v | 43 |  |
| GronwallAnalysis.v | 20 | Gronwall bounds, discrete ODE, growth factors                |
| HonestAssessment.v | 26 | alpha=2, per-mode balance, R(t) impossibility                |
| InvariantRegion.v | 28 | invariant region, boundary flow, self-consistency amplitude  |
| LowModeControl.v | 32 | energy ball, RHS bound, Peano, low mode bound                |
| MillenniumComplete.v | 37 | complete proof chain, two Millennium problems, A = exists    |
| NSComplete.v | 24 | unconditional + conditional results, wall, P4, publication   |
| NSProcessFinal.v | 22 | NS results, YM comparison, P4 perspective                    |
| PerModeBound.v | 28 | per-mode amplitude, harmonic sums, bootstrap                 |
| ProcessNS.v | 21 | Galerkin process {a_K}, energy E_K, enstrophy Omega_K        |
| ProcessVorticity.v | 13 | process vorticity, gap theorem, synthesis                    |
| RegularitySynthesis.v | 19 | per-mode chain, balance attractor, cascade damping           |
| ResolutionRegularity.v | 22 | Euler method, rational arithmetic, resolution convergence    |
| SmoothInitialData.v | 19 | smooth data, Fourier decay, invariant region entry           |
| TransientClosure.v | 19 | regularity chain, enstrophy bound, Sobolev hierarchy         |
| TriadicInteraction.v | 36 | triad counting, coupling bounds, forcing estimates           |
| TwoMillennium.v | 20 | two key inequalities, unified framework, final numbers       |
| UniformBounds.v | 37 | uniform energy, per-mode, enstrophy, palinstrophy, Sobolev   |
| Vorticity.v | 26 | vorticity omega, palinstrophy P, stretching S                |

## src/physics (14 files, 356 Qed)

| File | Qed | Description |
|------|-----|-------------|
| BornRule.v | 13 | born_prob, born_expectation, transition amplitudes           |
| Decoherence.v | 25 |  |
| Entanglement.v | 21 |  |
| HarmonicOscillator.v | 35 |  |
| InnerProductSpace.v | 36 | vectors (QVec n), scalars (Q)                                |
| MeasurementProcess.v | 19 | measurement, post_measurement, outcome_collection            |
| Orthogonality.v | 27 | vectors (QVec n), projections                                |
| QObservable.v | 16 | QObservable, matrix entry access, identity/diagonal matrices |
| QState.v | 19 | QState records, basis states, state inner product            |
| QuantumDynamics.v | 24 |  |
| Qubit.v | 42 |  |
| SpectralDichotomy.v | 30 | eigenspace, spectral_dichotomy, discrete/continuous spectrum |
| SpinChain.v | 32 |  |
| ThermodynamicArrow.v | 17 |  |

## src/process (297 files, 4190 Qed)

| File | Qed | Description |
|------|-----|-------------|
| Process2DPhysics.v | 27 | sigma_2d from eigenvalue ratio, correlation length |
| Process2DWeakCoupling.v | 25 |  |
| Process3DGlueball.v | 15 | eigenvalue_minus, eigenvalue_q, E₁, E₂, glueball mass |
| Process3DPhysics.v | 13 | sigma_3d, dimension ladder, gap_formula connection |
| Process3DSigmaCurve.v | 17 | sigma_3plus1d, spatial enhancement, dimension ordering |
| ProcessAccuracyPush.v | 9 | I0/I1 at beta=2 M=3, ratios, error comparison |
| ProcessAccuracySummary.v | 3 |  |
| ProcessAccuracyTable.v | 17 | accuracy data, exact Q numbers, comparison table |
| ProcessAdjunction.v | 28 | adjunction components, monad, comonad, complementary views |
| ProcessAlgebraUnified.v | 12 | all 10 process instances, hierarchy of process properties |
| ProcessAnalysis.v | 18 |  |
| ProcessAnomaly.v | 17 | FermionSpecies, MatterContent, cubic_anomaly, linear_anomaly |
| ProcessAnomalyCancel.v | 12 | is_vectorlike, sm_generation_chiral, generation_content |
| ProcessArithmetic.v | 17 | process_add, process_neg, process_sub, process_scale, proces |
| ProcessAsymptoticFreedom.v | 18 | discrete_beta, beta_from_u, af_coupling_process |
| ProcessAxiomAudit.v | 13 | DerivationStrength, axiom classifications |
| ProcessBHMicrostates.v | 16 | horizon_edges, microstates, microstate_entropy |
| ProcessBW.v | 9 | nested intervals [a_n, b_n] with width (b-a)/2^n |
| ProcessBackReaction.v | 15 | back-reaction strength, curvature from fields, feedback loop |
| ProcessBellInequality.v | 15 |  |
| ProcessBeta4.v | 9 |  |
| ProcessBlackHole.v | 17 | hawking_temperature, bh_entropy, evaporation_process |
| ProcessBlocking.v | 15 | blocked_eigenvalue, n_blocked_eigenvalue, blocking_process |
| ProcessBornCrossValidation.v | 5 |  |
| ProcessBornRule.v | 21 |  |
| ProcessBounds.v | 11 | has_process_mass_gap, pmg_cauchy, pmg_positive, pathological |
| ProcessBridge.v | 10 | cauchyseq_to_process, process_to_cauchyseq, bridge roundtrip |
| ProcessCCExplicit.v | 10 |  |
| ProcessCPViolation.v | 15 | n_mixing_angles, n_cp_phases, ckm_phase, jarlskog_type |
| ProcessCasimirCrossValidation.v | 4 |  |
| ProcessCategory.v | 20 | finite subcategories, process functors, natural transformati |
| ProcessChainVerified.v | 14 | 12 links from A=exists to Standard Model |
| ProcessClusterConnection.v | 15 | cluster decay, gap_ratio, correlation, mass extraction |
| ProcessCombinedTransfer.v | 14 | combined eigenvalues (tensor product), combined gap |
| ProcessComplexRules.v | 12 | ChiralERR, complex_rule, cp_transform |
| ProcessContinuumArgument.v | 4 |  |
| ProcessContinuumGapConnection.v | 1 |  |
| ProcessContinuumLimit.v | 17 | physical_mass, lattice_spacing, continuum_process |
| ProcessConvergenceRates.v | 15 |  |
| ProcessCore.v | 19 | RealProcess, is_Cauchy, process_equiv, in_interval, const_pr |
| ProcessCorrelationConnection.v | 11 | full_correlation, effective mass, sigma connection |
| ProcessCorrelationLength.v | 17 | corr_length, xi_process, xi_as_process |
| ProcessCosmologicalConst.v | 14 | lattice_volume, vacuum_density, cc_process |
| ProcessCoulombConnection.v | 4 |  |
| ProcessCoupling.v | 14 | coupling process, combined gauge+gravity coupling, RG flow |
| ProcessCouplingAnalysis.v | 3 |  |
| ProcessCrossing.v | 17 | gap as function of K, crossing process, K* detection |
| ProcessCrossingD.v | 13 | D-dimensional crossing process, crossing point K*(D) |
| ProcessDMCrossSection.v | 5 |  |
| ProcessDMPhenomenology.v | 9 | dm_mass, relic_abundance, dm_cross_section |
| ProcessDarkMatter.v | 21 | hidden roles, extended E/R/R, dark matter candidate |
| ProcessDecoherence.v | 13 | remaining_coherence_factor, coherence_process, traced_rule |
| ProcessDeconfining.v | 16 | deconfine_order, deconfine_transition, critical_beta |
| ProcessDerivative.v | 17 | difference quotients q(n) = (f(x+1/(n+1))-f(x))*(n+1) |
| ProcessDerivedVsConsistent.v | 20 | IFStrength, DerivationRecord, all_derivations |
| ProcessDimTransmutation.v | 20 | beta_0, exp_neg_crude, exp_neg_pade, lambda_qcd |
| ProcessDimension.v | 13 | D-dimensional gravity gap, lattice spacing, gauge independen |
| ProcessDimensionLadder.v | 16 | gap_formula(d), sigma(d), dimension ordering |
| ProcessDimensionSelect.v | 12 | graviton DOF, viable dimension, optimality criterion |
| ProcessDiscreteEinstein.v | 15 | the complete derivation chain |
| ProcessEFTHierarchy.v | 20 | eft_coupling, eft_threshold, eft_tower |
| ProcessERRDerived.v | 16 | HasParts, HasInteractions, HasAspects, err_from_principles |
| ProcessERRFermion.v | 18 | rule_symmetric, rule_antisymmetric, is_bosonic, is_fermionic |
| ProcessERRGauge.v | 12 | lattice sites, edge rules, gauge transforms |
| ProcessERRGaugeGroup.v | 12 | role classes, group elements, factorial products |
| ProcessERRGaugeSynthesis.v | 12 | the complete derivation chain |
| ProcessERRSymmetry.v | 15 | sites with roles in an E/R/R system |
| ProcessERRWilson.v | 12 | paths (edge sequences), Wilson loops, area/perimeter observa |
| ProcessEVT.v | 9 | grid maximizers x*(n) = argmax on (n+1)-point grid |
| ProcessEffectivePotential.v | 10 | V_eff, effective potential at several radii |
| ProcessElectroweak.v | 17 | electroweak_err, electric_charge, w_mass, z_mass_sq |
| ProcessElectroweakMasses.v | 20 | mW2_over_v2, mZ2_over_v2, mH2_over_v2, EWSpectrum |
| ProcessEmergencePhysics.v | 17 | physical_emergence, ground state, emergence process |
| ProcessEntanglement.v | 19 |  |
| ProcessErrorBounds.v | 6 |  |
| ProcessExactRGConnection.v | 15 | exact RG orbit, contraction, Cauchy, three proofs |
| ProcessExactSpectrumConnection.v | 1 |  |
| ProcessExtendedCP.v | 15 | n_cp_phases, extra_cp, baryon_asymmetry |
| ProcessExtremeAccuracy.v | 9 |  |
| ProcessFTC.v | 9 | derivative and integral processes linked by FTC |
| ProcessFatou.v | 16 | integral processes for function sequences, dominated bounds |
| ProcessFermion3D.v | 16 | BZCorner, all_corners, wilson_mass_3plus1 |
| ProcessFermionDet.v | 16 | det_process, wilson_dirac_2_gauge, chiral_limit |
| ProcessFermionDoubling.v | 12 | laplacian_entry, wilson_eigenvalue, fermion_propagator |
| ProcessFermionLoop.v | 18 | loop_prefactor, log_factor, delta_lambda, lambda_corrected |
| ProcessFermionMassAnalysis.v | 6 |  |
| ProcessFermionSpectrum.v | 20 | hopping_entry, sin_approx, lattice_momentum, fermion_eigenva |
| ProcessFermionSynthesis.v | 12 | fermions_from_first_principles, rule_sum_of_two_parts |
| ProcessFinalAssessment.v | 46 | every computed number, every derivation, every step |
| ProcessFinalMap.v | 1 |  |
| ProcessFiniteDim.v | 30 | vectors in Q^n (= nat → Q), inner product, norm, projections |
| ProcessFiniteRG.v | 13 |  |
| ProcessFourPrinciples.v | 25 | P1-P4 formalized, relationships, CIC connection, grand synth |
| ProcessFriedmann.v | 8 |  |
| ProcessFuncUnified.v | 12 | L² elements, operator processes, eigenvalue processes |
| ProcessGGAdjProcess.v | 17 | adjunction defect, defect process, ProcessAdjunction record |
| ProcessGGAdjStrict.v | 15 | unit η, counit ε, round-trip compositions |
| ProcessGGAdjSynthesis.v | 15 | three-level result, P1/P2 for physics, ground state, synthes |
| ProcessGGAdjWeak.v | 15 | weak unit, weak counit, topology preservation |
| ProcessGGGalois.v | 15 | geom_coarser, gauge_more_trivial, monotone functors |
| ProcessGRObservables.v | 2 |  |
| ProcessGRSynthesis.v | 1 |  |
| ProcessGUTScale.v | 15 | gut_coupling, su5_normalization, ratio_chain |
| ProcessGWSpeed.v | 5 |  |
| ProcessGaugeCategory.v | 20 | link variables (Q-valued characters on edges) |
| ProcessGaugeFullSynthesis.v | 2 |  |
| ProcessGaugeGravityUnification.v | 9 |  |
| ProcessGaussianQ.v | 18 | Qi, qi_add, qi_mul, qi_conj, qi_norm2 |
| ProcessGeodesic.v | 11 |  |
| ProcessGeomCategory.v | 24 | vertices, edges with Q-lengths, simplicial lattices |
| ProcessGeomGaugeBasic.v | 10 | F_obj, G_obj, effective_length, GaugeConfig, QGeometry |
| ProcessGeomGaugeFunctor.v | 23 | F_obj, G_obj, effective_length, round-trip compositions |
| ProcessGlobalGapConnection.v | 1 |  |
| ProcessGlueballExtended.v | 13 |  |
| ProcessGlueballMass.v | 29 | t₂ (second eigenvalue), energy levels, geometric check |
| ProcessGoldstone.v | 12 | breaking_direction, n_goldstone, gauge_boson_mass |
| ProcessGrandUnification.v | 22 | six_facts_phase_16a (6 layers), P1-P4 contributions, |
| ProcessGrassmann.v | 15 | GrassmannBasis, GrassmannElement, wedge product |
| ProcessGravGaugeCorrection.v | 15 | grav_correction, corrected_gap, no_hierarchy |
| ProcessGravRedshift.v | 9 |  |
| ProcessGravWave.v | 14 | GravPerturbation, h_plus, h_cross, inner_product |
| ProcessGravWavePMG.v | 13 | grav_wave_amplitude, grav_wave_process, grav_wave_damping_3d |
| ProcessGravWaveform.v | 10 | gw_amplitude, gw_waveform, waveform at 3 time steps |
| ProcessGravitonScattering.v | 11 |  |
| ProcessGravitonSelfEnergy.v | 25 | deficit_4d, Hessian, self-energy, propagator, 1-loop |
| ProcessGronwall.v | 18 | discrete Gronwall iterates u(n) |
| ProcessGroup.v | 26 | Z_level, Q_level, element process, free group word levels |
| ProcessHB.v | 7 | grid points at spacing delta (Lebesgue number) |
| ProcessHVP.v | 7 |  |
| ProcessHVPConvergence.v | 5 |  |
| ProcessHeisenberg.v | 22 |  |
| ProcessHierarchyResolution.v | 15 |  |
| ProcessHiggsMassCorrected.v | 14 | mH2_corrected, mH2_over_mZ2_corrected, mH2_mZ2_observed |
| ProcessHiggsMechanism.v | 13 | higgs_potential, higgs_vev_sq, higgs_mass_sq |
| ProcessHiggsPotentialERR.v | 18 | mu_squared, lambda_param, vev_squared, higgs_potential_err |
| ProcessHiggsRatio.v | 6 |  |
| ProcessHiggsVEV.v | 15 | mW2_derived, mZ2_derived, mH2_derived, DerivedSpectrum |
| ProcessHigherDComparison.v | 6 |  |
| ProcessHolographic.v | 17 | bulk_edges, boundary_edges, holographic_bound |
| ProcessHomomorphism.v | 16 | level-wise group maps, kernel/image elements |
| ProcessIVT.v | 13 | midpoints c(n) of nested intervals via bisection |
| ProcessInflation.v | 19 | slow_roll_epsilon, inflation_process, e_fold_count |
| ProcessIntegral.v | 12 | partial Riemann sums RS(f, a, (b-a)/(n+1), n+1) |
| ProcessIntrinsicDefect.v | 23 | geom_distance, intrinsic_defect, relative_defect |
| ProcessKappaAnalysis.v | 5 |  |
| ProcessKappaDerivation.v | 15 |  |
| ProcessL2.v | 21 | L² elements (= nat → Q), norm process, inner product process |
| ProcessL4Variational.v | 12 | action functionals, edge configurations, perturbations |
| ProcessLambShiftConnection.v | 3 |  |
| ProcessLambdaQCD.v | 4 |  |
| ProcessLatticeFermion.v | 11 | fermion_hopping, fermion_gap, fermion_has_mass |
| ProcessLatticeObservable.v | 17 | neg_ln_taylor_alias, LatticeObservable, sigma_observable |
| ProcessLatticeTopology.v | 24 |  |
| ProcessLebesgue.v | 17 | step-function integrals of increasing fineness |
| ProcessLightCone.v | 12 | is_timelike, is_null, is_spacelike, causally_connected |
| ProcessLightDeflection.v | 6 |  |
| ProcessLimitColimit.v | 20 | process products, equalizers, coproducts, directed colimits |
| ProcessLinalgConnection.v | 5 |  |
| ProcessLorentzian.v | 15 | edge_sign, signed_length_sq, spacetime_interval |
| ProcessLorentzianRegge.v | 9 | signed_triangle_area, lorentzian_regge_action, wick_rotate |
| ProcessLorentzianSynthesis.v | 10 | signed_lattice_six_facts, phase_22_complete |
| ProcessMWOneLoop.v | 11 |  |
| ProcessMassHierarchy.v | 13 | lepton/quark FermionRoles, quark_mass_ratio, n_fermion_level |
| ProcessMeasureTheory.v | 22 | step-function approximations, indicator integrals, measure p |
| ProcessMeasureUnified.v | 9 | unified pattern instances (IVT, EVT, ODE, Measure, etc.) |
| ProcessMeasurement.v | 13 |  |
| ProcessMillenniumConnection.v | 1 |  |
| ProcessNavierStokesConnection.v | 3 |  |
| ProcessNeutrinoMass.v | 20 | Majorana condition, seesaw, P3 hierarchy, suppression |
| ProcessNeutrinoRatio.v | 11 |  |
| ProcessNielsenNinomiya.v | 12 | LatticeFermionAction, wilson_action, staggered_action |
| ProcessNoCloning.v | 12 |  |
| ProcessNoetherian.v | 17 | ascending chain values, stabilization witnesses |
| ProcessNonAbelianERR.v | 13 | QMatrix, mat_mul_2, mat_trace_2, gauge_conjugate_2 |
| ProcessNonAbelianSU2.v | 13 | transfer_eigenvalue_alias, sm_dim, gauge_dims_sum_6 |
| ProcessODE.v | 20 | Euler method iterates, Picard-Lindelöf process |
| ProcessODEExamples.v | 20 | exponential ODE, decay ODE, logistic growth |
| ProcessOS123Connection.v | 1 |  |
| ProcessOSConnection.v | 16 | OS1-OS5, RP, cluster, correlation decay |
| ProcessOpenQuestions.v | 48 | open questions, future directions, honest score |
| ProcessOperatorFA.v | 18 | operator processes (nat → (nat → Q) → (nat → Q)) |
| ProcessP3Dynamics.v | 9 | geometry processes, refinement, total length, change |
| ProcessP3Einstein.v | 10 | combined constraints, flat/vacuum solutions, Einstein compar |
| ProcessP3Gravity.v | 11 | metric consistency, curvature bounds, energy constraints |
| ProcessP3GravitySynthesis.v | 10 | the complete derivation chain |
| ProcessP3Metric.v | 13 | finite ordered sets, graph distances, Q-metrics |
| ProcessPMGEssential.v | 8 | discrete vs essential spectrum eigenvalues |
| ProcessPMGMarkov.v | 15 | transition probabilities, eigenvalues at level n |
| ProcessPMGQuantum.v | 15 | energy levels E_k(n) at truncation n |
| ProcessPMGSchrodinger.v | 18 | eigenvalues of -Δ+V on [0,L]^d at grid size n |
| ProcessPMGUnified.v | 12 | all PMG variants (Markov, quantum, Schrödinger, essential) |
| ProcessPathBSynthesis.v | 14 | Regge lattice, gauge+gravity, crossing, Planck scale |
| ProcessPathOrdering.v | 11 | path_product_2, wilson_loop_na, plaquette_action_na |
| ProcessPauliExclusion.v | 16 | pauli_exclusion, occupation bounds, fermionic path weight |
| ProcessPhysicalSigma.v | 29 | I_0, I_1 partial sums, physical sigma |
| ProcessPhysicsSynthesis.v | 20 | derivation chain, physical explanations, open questions |
| ProcessPicard.v | 32 | Picard iterates y_n(t) (rational approximations) |
| ProcessPlanckLength.v | 16 | planck_length_sq, planck_ratio, defect_scale |
| ProcessPlaquette.v | 16 |  |
| ProcessPlaquetteCurve.v | 13 |  |
| ProcessPlaquetteExtended.v | 19 |  |
| ProcessPlaquetteFix.v | 9 |  |
| ProcessPolyakovLoop.v | 10 |  |
| ProcessPostNewtonian.v | 4 |  |
| ProcessPrecession.v | 6 |  |
| ProcessProbability.v | 16 |  |
| ProcessProcessPhysics.v | 10 | planck_length_sq, energy_gap, entropy_max |
| ProcessProjectiveConnection.v | 2 |  |
| ProcessProtonDecay.v | 14 | alpha_gut, gut_mass_ratio, proton_lifetime |
| ProcessProtonStructure.v | 14 | mass_ratio, lambda_qcd_along_rg_flow, hierarchy_process |
| ProcessQMCrossValidation.v | 8 |  |
| ProcessQMSynthesis.v | 2 |  |
| ProcessQuantization.v | 16 | quantization strength, vacuum energy, quantization process |
| ProcessQuantumGravity.v | 20 | weak/strong gravity regimes, Planck threshold, |
| ProcessQuantumZeno.v | 14 | survival_prob, zeno_probability, zeno_frozen |
| ProcessRGFlow.v | 16 | rg_step, rg_iterate, rg_flow_process, discrete_beta |
| ProcessRGHigherOrder.v | 17 | t1_at_M, blocked_t1, gap_correction, rg_gap_chain |
| ProcessRGPrecision.v | 16 | rg_derivative_at_4, distance_from_fp, rg_map_at_M |
| ProcessRGRigorConnection.v | 4 |  |
| ProcessRGTrajectory.v | 20 | ratio_process steps 3-5, sin2 at each step, crossing theorem |
| ProcessRGWeinberg.v | 23 | rg_hyper_mild, dual_rg, ratio_process |
| ProcessRegge.v | 18 | edges with Q-lengths, vertices with deficit angles |
| ProcessRegge4D.v | 13 | deficit_4d, regge_action_4d, regge_equation_4d |
| ProcessReggeTransfer.v | 18 | gravity transfer matrix, eigenvalues, spectral gap |
| ProcessReggeVariation.v | 19 | total deficit sum, uniform Regge action, finite differences |
| ProcessRing.v | 24 | polynomials at each truncation level, ideal generators |
| ProcessRoleConstraints.v | 9 | one_species_trivial, two_species_constraint, perturbed_sm |
| ProcessSU2DetailConnection.v | 1 |  |
| ProcessSU3Gauge.v | 16 | SU3Link, su3_plaquette, Gell-Mann matrices |
| ProcessSU3Matrix.v | 18 | mat_mul_3, mat_trace_3, mat_det_3, gauge_conjugate_3 |
| ProcessScaleMatching.v | 3 |  |
| ProcessSchwarzschildRegge.v | 17 | schwarzschild_factor, schwarz_time_edge, schwarz_radial_edge |
| ProcessSeries.v | 13 | partial sums S_n = a_0 + a_1 + ... + a_n |
| ProcessSigmaCurve.v | 30 | t₀ at multiple β, relative gap, σ(β) curve |
| ProcessSigmaHigherM.v | 26 | eigenvalues at M=1 (two Bessel terms), sigma(M) process |
| ProcessSigmaM2.v | 13 | I0(M=2), I1(M=2), ratio, sigma convergence table |
| ProcessSigmaM3.v | 16 | I₀(M=3), I₁(M=3), ratio, σ convergence |
| ProcessSimple.v | 19 | Riemann sum processes, indicator processes |
| ProcessSimplex4D.v | 19 | Simplex4D, edge_4d, triangle_4d, tetrahedron_4d |
| ProcessSpacetime.v | 12 | EdgeType, STEdge, SpacetimeLattice |
| ProcessSpecificHeat.v | 10 |  |
| ProcessSpectral.v | 19 | eigenvalue processes (nat → Q), spectral gap process |
| ProcessSpectralIndex.v | 7 |  |
| ProcessSpectralTheoryQ.v | 18 |  |
| ProcessSpinStatistics.v | 18 | spin_stat_connection, exchange_sign, partition_function |
| ProcessStability.v | 14 | width factor, transition width, stability criterion |
| ProcessStaggered.v | 11 | n_tastes, staggered_phase, taste_splitting |
| ProcessStandardModel.v | 12 | sm_role_count, sm_matter_species, sm_generations |
| ProcessStep11Synthesis.v | 14 | step11 experimental numbers, comparison table |
| ProcessStep12Synthesis.v | 14 | SU(3) matrices, fermion determinant, True cleanup |
| ProcessStep3Synthesis.v | 15 | the complete Step 3 result |
| ProcessStep4Synthesis.v | 12 | step4_ten_facts_summary, step4_fraction_289_384_positive |
| ProcessStep5Synthesis.v | 11 | step5_complete, derived/not_derived inventories |
| ProcessStep8Synthesis.v | 13 | step8_complete, step8_gap_tension_and_cauchy |
| ProcessStepASynthesis.v | 5 |  |
| ProcessStepFinalSynthesis.v | 9 | step5_7_summary, key results from earlier files |
| ProcessStringTension.v | 46 | neg_ln_taylor, string_tension, sigma_process |
| ProcessStrongCP.v | 39 | topological charge, winding number, θ vacuum energy, χ_top |
| ProcessStrongCouplingComparison.v | 9 | sigma_sc = 3/(4*beta), comparison with sigma_phys |
| ProcessSuperposition.v | 13 | superposition, interference_term, mixture_vs_super |
| ProcessSymBreaking.v | 16 | is_role_symmetric, break_rule, broken_symmetry_order |
| ProcessSynthesisCleanup1.v | 6 |  |
| ProcessSynthesisCleanup2.v | 6 |  |
| ProcessSynthesisCleanup3.v | 6 |  |
| ProcessSynthesisStrengthened.v | 18 | verified theorems referencing proven lemmas |
| ProcessTaylor.v | 13 | Taylor polynomials T_n(x) = Σ_{k=0}^{n} a_k * (x-c)^k / k! |
| ProcessThermodynamicConnection.v | 10 | domain wall cost, Peierls argument, gap stability |
| ProcessThermodynamics.v | 11 |  |
| ProcessThetaExplicit.v | 21 |  |
| ProcessThreeCoupling.v | 16 | rg_strong, triple_rg, coupling_ordering |
| ProcessTime.v | 14 | state at time, time irreversibility, geometry complexity |
| ProcessTopCompact.v | 16 | interval endpoints, ball covers, chain indices |
| ProcessTopConnected.v | 16 | path parameter t ∈ [0,1] ∩ Q, linear interpolation |
| ProcessTopMetric.v | 17 | rational distances, Lipschitz constants |
| ProcessTopOpen.v | 14 | rational balls B(c, r) with c, r ∈ Q |
| ProcessTopUnified.v | 10 | topology concepts (open, metric, compact, connected) |
| ProcessTwoLoopWeinberg.v | 14 | alpha_em, beta12, delta_one_loop, sin2_corrected |
| ProcessUncertaintyBound.v | 22 |  |
| ProcessUncountable.v | 7 | nested intervals avoiding each enumerated process |
| ProcessUnified.v | 12 | all five theorem-as-process constructions |
| ProcessUnifiedLattice.v | 17 | unified_action, back_reaction, unified_gap |
| ProcessUniversalAdjunction.v | 24 | EffLengthFn class, two instances, universal properties |
| ProcessUniversality.v | 13 |  |
| ProcessUniversalityExplicit.v | 5 |  |
| ProcessVacuumEnergy.v | 18 | vacuum eigenvalue t₀, mode energies, total fluctuation energ |
| ProcessWMassRatio.v | 7 |  |
| ProcessWave5Synthesis.v | 14 | all Wave 5 results, project-wide statistics |
| ProcessWeinbergAngle.v | 14 | sin2_weinberg, cos2_weinberg, r_physical, rho_parameter |
| ProcessWholeness.v | 24 | non-forgettable systems, emergence degree, wholeness process |
| ProcessWightmanConnection.v | 18 | W1-W5 Wightman axioms, rigorous QFT, mass gap connection |
| ProcessWilsonDirac.v | 16 | hop_2, wilson_dirac_2, det_2, hop_4, wilson_dirac_4, det_wil |
| ProcessWilsonLoop.v | 8 |  |
| ProcessYMCapstone.v | 18 |  |
| ProcessYukawa.v | 14 | FermionRole, yukawa_coupling, fermion_mass, level_distance |
| ProcessZetaComputation.v | 15 | zeta_term, zeta_partial_2, zeta_5_2, zeta_10_2 |
| ProcessZetaConnection.v | 3 |  |
| ProcessZetaValues.v | 10 | zeta_5_s for s=2,3,4, error bounds 1/K |

## src/projective (6 files, 197 Qed)

| File | Qed | Description |
|------|-----|-------------|
| ConnectionTheorems.v | 22 |  |
| ProcessMeasure.v | 32 |  |
| ProcessOperator.v | 29 |  |
| ProjectiveLimit.v | 38 |  |
| ProjectiveSystem.v | 41 |  |
| QuantumTower.v | 35 |  |

## src/stdlib (465 files, 5461 Qed)

| File | Qed | Description |
|------|-----|-------------|
| A1_ProcessSheaf.v | 8 | local_section, global_section, restriction, gluing |
| A1_SpecProcessRing.v | 13 | eval_ideal, is_proper_ideal, spec_nat_correspondence |
| A2_InstantonClass.v | 6 |  |
| A2_MonopoleClass.v | 4 |  |
| A2_ProcessKTheory.v | 13 | K0Class, k0_rank, k0_add, projective_rank, k0_neg |
| AbstractGap.v | 10 | gap_from_trace_ratio, ising_has_gap, no_1d_transition |
| AbstractSynthesis.v | 7 | abstract_vs_concrete, operator_gap, process_classification |
| Adjunction.v | 5 |  |
| AdjunctionInstances.v | 3 |  |
| AdvancedExamples.v | 13 |  |
| AreaLawSynthesis.v | 4 |  |
| AtomicClassification.v | 10 | atomic_gap function, concrete gap values for H and He |
| AuctionTheory.v | 22 | bids (list Q), valuations (list Q) |
| Automata.v | 20 | states (nat), alphabet symbols (nat) |
| BandGap.v | 8 | Band gap formula, Qabs handling, concrete gaps |
| BandSynthesis.v | 5 | Periodic tridiag, band gap, ring vs chain |
| BekensteinLattice.v | 15 | lattice paths, grid boundaries, gapped Ising model *) |
| BernsteinVazirani.v | 16 | bv_f (inner product mod 2), classical_queries, quantum_queri |
| BerryPhase.v | 13 | ground states gs_0..gs_3, overlaps, Berry product |
| BerrySynthesis.v | 7 | Berry product, double cycle, quaternion i^2 = -I |
| BetterLogarithm.v | 9 | ln_taylor4, ln_pade22, log approximation analysis |
| BlochHamiltonian.v | 10 |  |
| BlochTheorem.v | 12 | Band energy at k=0 and k=pi, direct gap, gap closing |
| CFMatrixProduct.v | 14 | cf_matrix, cf_product, convergent_from_matrix |
| CFSFTBridge.v | 10 | cf_sft_equivalence, period_eigenvalue_process |
| CFunction.v | 10 | C_function, C_monotone |
| CTheoremRG.v | 6 | C_rg_step, delta_C, coupling_step_and_C_comparison |
| CTheoremSynthesis.v | 3 | c_theorem_synthesis |
| Category.v | 20 | objects (types), morphisms (structure-preserving maps) |
| CategoryStatExamples.v | 16 | concrete computations across all Batch 4 modules |
| ChainComplex.v | 14 |  |
| ChapmanKolmogorov.v | 15 | ck_sum, chapman_kolmogorov concrete instances |
| CharacteristicPolynomial.v | 14 | newton_step, char_poly_eval, eigenvalue_newton_process |
| ChebyshevConnection.v | 17 | Tridiagonal matrix T_K, polynomial coefficients as list Q |
| ChernInsulator.v | 8 |  |
| ChernNumber.v | 13 | Sign flips at plaquettes, count_negatives, topological invar |
| ClassificationSynthesis.v | 9 | full_classification, hierarchy_theorem |
| ClockModel.v | 8 | clock3_cos, clock3_transfer, clock3_eigenvalues |
| ClockSynthesis.v | 6 | clock_potts_comparison, universality classes, transition typ |
| Combinatorics.v | 22 | natural numbers, finite sets/sequences |
| CommutatorComplex.v | 11 | XI_4, Pi_4 (tensor products), comm_4 (commutator) |
| ComplexCorrectionSynthesis.v | 9 | All theorems from OscillatorCorrection, ComplexOverQ, Comple |
| ComplexOscillator.v | 15 | number_op, osc_hamiltonian (H = N + 1/2 on finite lattice) |
| ComplexOverQ.v | 18 | complex_mat, C_one, C_i, C_zero, complex_mod_sq, complex_con |
| ComplexQuantumGate.v | 15 | S_gate, Z_gate, CNOT, mat4_mul (4x4 matrix operations) |
| ConditionalProbability.v | 26 | events, random variables, probabilities |
| ConductivityDecidable.v | 11 | Gap value, conductor/insulator predicates, phase diagram |
| ConfinementConnection.v | 12 | ConfinementClass, classify_confinement, mass_gap_289_384 |
| ConfinementGapping.v | 17 | gap_ratio, gapping_transition, monotone_gapping |
| ConfinementSynthesis.v | 8 | confinement_grand_synthesis, potential_to_gap, classificatio |
| ConnectionCircle.v | 8 | i_pow_0..3, i⁴=I cycle |
| ConnectionSynthesis.v | 6 | All results from DistinctionConnection, GaussianSpiral, Comm |
| ContinuumConvergence.v | 18 | convergence_at_K, error_process, inverse_square_and_two_equalities |
| ControlTheory.v | 21 | states (QVec n), inputs (QVec m), outputs (QVec p) |
| ConvergenceSynthesis.v | 3 | convergence_synthesis |
| ConvexAnalysis.v | 22 | points in domain, function values |
| CornellPotential.v | 16 | cornell_potential, cornell_sigma0, cornell_pos_at_r10 |
| CosmologySynthesis.v | 5 | WDW equation, bounce cosmology |
| CoulombKernel.v | 10 | Coulomb kernel K(M,i,j), lattice discretization |
| CreditScoring.v | 22 | features (list Q), weights (list Q), scores (Q) |
| CutDistinction.v | 13 | graph cuts, independent cut families, entropy from cuts *) |
| CutHolographySynthesis.v | 8 | graph cuts, entropy bounds, entanglement, Bekenstein area la |
| D1_DerivedFunctor.v | 20 | chain complexes, derived functor levels, corrections |
| D1_LoopConvergence.v | 14 | partial sums, Cauchy criterion, convergence bound |
| D1_LoopExpansion.v | 13 | loop order, coupling constant, factorial |
| DensityMatrix.v | 10 |  |
| DeutschAlgorithm.v | 8 | 4x4 matrices (H tensor H, CNOT, oracle), balanced/constant |
| DiscreteCircle.v | 18 |  |
| DiscreteEntropy.v | 9 | log2_approx, entropy_term, discrete_entropy |
| DiscreteGradientFlow.v | 10 | heat_step_3, heat_plan, heat_process |
| DiscreteMathExamples.v | 12 | cross-module computation examples |
| DistinctionAsBoundary.v | 13 | boundary_dim, info_per_distinction, boundary_area, entropy_f |
| DistinctionConnection.v | 15 | distinction_sides, planes_from_sides, i_pow cycle |
| Distributions.v | 23 | outcomes with associated probabilities |
| DomainExamples.v | 14 |  |
| DynamicalZeta.v | 11 | zeta_det_2x2, zeta_coeff, golden_zeta_fib |
| EdgeStates.v | 10 | Bulk energy bands from d_z, edge state eigenvalue, gap analy |
| EigenvalueUnification.v | 5 |  |
| EinsteinTensorProcess.v | 16 | einstein_G, einstein_process, deficit_angle_at_valence_6_again |
| EntanglementEntropy.v | 15 |  |
| EntanglementFromGreen.v | 12 | eigenvalue ratios, entanglement probabilities, entropy appro |
| EntropyConvergenceRate.v | 12 | entropy_oscillation, entropy_distance |
| EntropyProcess.v | 29 | fib, phi_process, h_golden_process, h_full_process |
| EntropyProcessSynthesis.v | 4 | entropy_process_synthesis |
| EntropySynthesis.v | 7 | chaos_trinity |
| EntropyTransferConnection.v | 8 | gap_as_entropy, ln2_constants_equal_and_gap_1_pos |
| Estimation.v | 18 | parameter estimates, likelihoods, prior/posterior |
| EulerProductQ.v | 18 | primes_list, euler_factor_2, euler_product_2, partial produc |
| ExactPartitionFunction.v | 8 | Z_b1, free_energy, entropy_thermo |
| FibonacciGreen.v | 11 | addition formula, Cassini identity, determinant process |
| FibonacciVerify.v | 8 | OEIS A000045 (Fibonacci), A000032 (Lucas), Cassini |
| FiniteGroup.v | 13 |  |
| FiniteSizeBox.v | 17 | correction_K2, correction_scaling, relative corrections |
| FiniteSizeClassification.v | 15 | CorrectionType, classify_correction, correction_table |
| FiniteSizeComparison.v | 8 | Ising rate, oscillator rate, power comparisons |
| FiniteSizeCritical.v | 15 | alpha_box_energy, alpha_box_spacing, alpha_walk_return, scal |
| FiniteSizeHydrogen.v | 15 | H_hydrogen matrix entries, traces, Newton identities |
| FiniteSizeIsing.v | 14 | ising_ratio (28/37), ising_correction, free_energy_correctio |
| FiniteSizeMagnetization.v | 15 | qpow, ising_magnetization, concrete values at r=28/37 |
| FiniteSizeOscZ.v | 11 | Geometric partition Z(K), exp approximation, correction term |
| FiniteSizeProcessRefinement.v | 9 | Finite-size significance thresholds, correction magnitudes |
| FiniteSizeScaling.v | 9 | beta_c process, FSS formula, critical exponent ν |
| FiniteSizeScalingV2.v | 15 | Qpow_local, ising_magnetization, mag_N1..N4, scaling |
| FiniteSizeSpacing.v | 10 | spacing_ratio_ideal, spacing_ratio_K5, deviation |
| FiniteSizeSynthesis.v | 10 | All finite-size correction results combined |
| FiniteSizeTwoParticle.v | 9 | Single-particle energy, two-particle additive spectrum, inte |
| FiniteSizeWalk.v | 12 | binom_2K_K, P_return, pi_from_walk |
| FormalLanguages.v | 18 | words (list nat), regular expressions |
| FormalVerification.v | 20 | formulas (inductive type), valuations (nat -> bool) |
| FractalSynthesis.v | 7 | ifs_left, ifs_right, fractal_synthesis |
| Functor.v | 18 | functors (structure-preserving maps between categories) |
| GCD.v | 22 | natural numbers |
| GRProcessComplete.v | 11 | gr_process_complete, gr_comparison |
| GameTheory.v | 25 | strategy profiles |
| GaugeFromPlanes.v | 15 | su_generators, su_planes, su_off_diag, su_diagonal |
| GaugeGravityQG.v | 4 |  |
| GaugeOSClosure.v | 7 |  |
| GaugeRemainingClosure.v | 5 |  |
| GaugeSynthesis2.v | 8 | Gell-Mann matrices, rotation plane counting, Standard Model |
| GaussianPrimes.v | 15 | gauss_norm, concrete representations of primes as sums of sq |
| GaussianSpiral.v | 14 | fib_Q, norm_multiplicative, spiral growth on Z[i] |
| GaussianZeta.v | 16 | r2(n) function, partial sums, circle point count |
| GaussianZetaPi.v | 13 | chi4, L_chi4_partial, r2 (representations as sum of two squa |
| GaussianZetaProduct.v | 10 | gaussian_zeta_2, catalan_partial |
| GellMannExplicit.v | 15 | lambda1, lambda2, lambda3, lambda8_scaled as 3x3 Q matrices |
| GoldenCritical.v | 11 | golden_det, golden_abs_det, golden_trace, golden_disc, Fibon |
| GradientFlowSynthesis.v | 5 | gradient_flow_synthesis |
| GrandVerification.v | 5 | grand_verification theorem |
| Graph.v | 30 | nodes (nat), edges (nat * nat) |
| GraphAlgorithms.v | 20 | graphs, traversal orderings |
| GraphCuts.v | 18 | graphs (P4, C3, K4), cuts (vertex subsets), adjacency matric |
| GraphLaplacian.v | 12 | path_adj, path_degree, graph_laplacian, cycle_laplacian |
| GravitonSelfEnergy.v | 12 | graviton_propagator, self_energy_integrand, graviton_self_en |
| GravitonSpectrum.v | 7 |  |
| GreenDeepSynthesis.v | 15 | All four views unified through golden mean matrix |
| GreenDeterminant.v | 15 | det2, is_conservative, is_dissipative, is_expanding |
| GreenFunction.v | 20 | Mat2, mat2_pow, green, trace_process |
| GreenGauge.v | 11 | qpow_nat, transfer_as_mat2, correlator_as_green_ratio |
| GreenPathIntegral.v | 20 | Path, path_weight, hadamard_like |
| GreenResolvent.v | 15 | resolvent_det, R_00_golden |
| GreenSpectral.v | 18 | char_p, char_q, golden_char, mode_ratio |
| GreenSpectralSynthesis.v | 12 | recurrence verification, full shift doubling, mode ratio |
| GreenSynthesis.v | 5 | green_unification |
| GroupTheory.v | 22 | group members |
| GroverPhase.v | 10 | grover_oracle (marks target 2), grover_diffusion, uniform st |
| H1_IndexTheorem.v | 12 | analytic index, topological index, Euler char |
| H1_LatticeDirac.v | 12 | lattice sites, Dirac matrix, kernel dimension |
| H2_ChernClass.v | 11 | angular deficit, Chern number, valence |
| H2_StructureSynthesis.v | 9 | derived functors, loop expansion, index theorem, Chern class |
| H2_TopologicalCharge.v | 13 | plaquette charge, total Q_top, instanton number |
| H3_PersistentExamples.v | 4 |  |
| H3_PersistentHomology.v | 5 |  |
| HalfDistinction.v | 16 | i_power, half_turn, quarter_turn |
| HamiltonianProcess.v | 10 |  |
| HartreeConvergence.v | 8 | Geometric error bound qpow, iteration error estimates |
| HartreeProcess.v | 15 | Mixing parameter, potential mixing function, convergence pro |
| HartreeSynthesis.v | 7 | Padé approximant, Coulomb kernel, Hartree convergence bound |
| HausdorffDimension.v | 9 | cantor_count, cantor_width, cantor_log_ratio_approx, dim_proces |
| HeatKernelLattice.v | 13 | heat_kernel, heat_ratio, spectral_dimension_indicator |
| HeisenbergFiniteSize.v | 14 | heisenberg_error, error_norm_sq, relative_error_sq |
| HeisenbergReturn.v | 15 | X_op, P_op (position/momentum), XP_comm (commutator matrix) |
| HeisenbergSynthesis.v | 7 | All results from HeisenbergReturn, FiniteSize, Oscillator, U |
| HeisenbergUncertainty.v | 10 | comm_exp_K2, comm_exp_K3, uncertainty bounds |
| Hessian.v | 22 | function f, derivative f', second derivative f'', step size  |
| HolographicBound.v | 11 | satisfies_holographic_bound, bh_entropy, bh_horizon_area |
| HolographicEntropy.v | 12 | sphere_area_coefficient, G_newton, four_G_newton, bekenstein_e |
| HolographicKac.v | 9 | boundary_sites, interior_sites, total_sites, boundary_fracti |
| HolographicSynthesis.v | 7 | all definitions from Boundary, Entropy, Bound, Kac modules |
| HomologySynthesis.v | 5 |  |
| HydrogenBalmer.v | 10 | balmer function, concrete values, series ordering |
| HydrogenClassification.v | 13 | hydrogen_gap, gap values, gap shrinking |
| HydrogenCorrection.v | 10 | SpectralClass, classify functions, comparison lemmas |
| HydrogenGrandSynthesis.v | 8 | Key results from all three layers + spectral series |
| HydrogenLikeAtoms.v | 12 | H_atom matrix, E1_scaled energy levels, diagonal/off-diagona |
| HydrogenLikeSynthesis.v | 8 | H_atom matrix, E1_scaled, ratio_21, deviation_21 |
| HydrogenPadeScreening.v | 10 | Effective charge Z_eff via Padé, tridiagonal Hamiltonian H_p |
| HydrogenPhaseTransition.v | 10 | phase classification (symmetric/broken), transition points |
| HydrogenProcess.v | 12 | E_ratio, correction_coeff, eigenvalue bounds |
| HydrogenRadial.v | 17 | H_hydrogen (kinetic + Coulomb), matrix entries, trace |
| HydrogenRadialSynthesis.v | 10 | Grand summary of Hamiltonian, traces, process convergence, c |
| HydrogenRungeLenz.v | 10 | J3_entry, K3_entry, commutator |
| HydrogenSO4.v | 16 | so4_dim, degeneracy, angular decomposition |
| HydrogenScreening.v | 15 | screened_ratio, screening parameter r_s (in tenths) |
| HydrogenScreeningSynthesis.v | 8 | screened_ratio, symmetry_breaking, phase transition, reentra |
| HydrogenSymmetryBreaking.v | 12 | symmetry_breaking measure, breaking at small/large screening |
| HydrogenSymmetrySynthesis.v | 10 | SO(4) dimension, degeneracy, angular decomposition, commutat |
| HydrogenTraces.v | 11 | trace_H, trace_H2, Newton identity coefficients |
| HydrogenTwoMatrices.v | 11 | T_angular, eigenvalue products, t_j² values |
| HydrogenUniversalRatio.v | 10 | ratio_21 (E2/E1 ratio), deviation from 1/4 |
| I1_CorrelationFromZ.v | 9 | observable_from_Z, connected_correlator, susceptibility |
| I1_FormalPathIntegral.v | 17 | factorial_Q, exp_approx, partition_fn, action_process |
| I1_PathIntegralSynthesis.v | 6 | sigma_from_Z, plaquette_from_Z, gap_from_Z |
| I2_StatMech.v | 10 | boltzmann_weight, entropy_approx, free_energy, ln_approx |
| I2_Thermodynamics.v | 11 | energy_from_Z, heat_capacity, phase_crossover |
| IndexAnomalyUnification.v | 3 |  |
| InformationTheory.v | 20 | probability distributions, information measures |
| InvariantMeasureProcess.v | 12 | golden_markov, invariant measure, measure_process |
| InverseProblem.v | 13 | trace_to_det, char_poly_from_traces, inverse_from_full_green |
| Ising1D.v | 13 | exp_taylor, ising_1d, lambda_plus/minus, Z_ising, energy_isi |
| Ising1DVerify.v | 12 | ising_correlator, correlation decay, high-β check |
| Ising2DSynthesis.v | 5 | onsager_synthesis |
| Ising2DThermodynamics.v | 11 | even_block_det, gap_squared |
| Ising2DTransfer.v | 13 | Mat4, mat4_pow, exp_Q, ising_2d_transfer, trace4 |
| Ising2DWidth3Onsager.v | 9 | w2_disc, w3_disc, gap_comparison, scaling |
| Ising2DWidth3Reduced.v | 10 | ising_w3_transfer, block entries, eigenvalue bounds |
| IsingAsZeta.v | 10 | ising_spectral_zeta, spectral comparison |
| IsingZeta.v | 8 | Transfer matrix trace powers, spectral zeta partial sums |
| KacOnLattice.v | 9 | M_upper, M_lower, isospectral pair |
| LFunctionQ.v | 15 | chi4_prime, L_factor_1, L_product_1, partial products |
| LagrangeTheorem.v | 12 | cf_period_matrix, sqrt2_period, sqrt3_period |
| LaplacianAllConstantsSynthesis.v | 8 | Tridiagonal spectrum, distinction², boundary conditions, con |
| LaplacianDistinction.v | 12 | Functions nat -> Q, distinction operators Δ and Δ² |
| LaplacianPiDerivation.v | 9 | Boundary conditions, discrete eigenfunctions, eigenvalue for |
| Lattice.v | 30 | lattice members (ordered values) |
| LatticeBerryCurvature.v | 13 | Ground states at k-points, overlaps, plaquette product |
| LatticeChernFull.v | 12 | d_z component at BZ points, sign counting on 4x4 grid |
| LiYorkeSensitivity.v | 10 | orbits_approach, orbits_separate, is_sensitive, x0, y0 |
| LiYorkeSynthesis.v | 6 | tent_period3_exists, li_yorke_from_lyapunov |
| LocalitySynthesis.v | 8 | locality_grand_synthesis, bandwidth_determines_spectrum |
| LocalityTridiag.v | 14 | laplacian_1d, biharmonic_1d, tridiag_locality |
| LoopUnification.v | 3 |  |
| LyapunovProcess.v | 13 | tent_map, doubling_map, logistic_map, lyapunov_sum |
| LyapunovSynthesis.v | 7 | lyapunov_classification, tent_topological_entropy, pesin_ten |
| MDPFoundations.v | 24 | states, actions, transitions, rewards |
| MatN.v | 11 | MatN, matN_mul, matN_pow, traceN, greenN, exp_QN |
| MathExamples.v | 15 |  |
| MeasureEntropy.v | 12 | row_entropy, measure_entropy, Kolmogorov-Sinai |
| MeasurementProcessF.v | 8 |  |
| MetricSpace.v | 18 | points of the space                                          |
| ModularArith.v | 22 | natural numbers modulo m |
| Monad.v | 20 | monadic values (wrapped computations) |
| MultiAgent.v | 18 | agent states (nat -> Q), communication graph |
| NISTSynthesis.v | 8 | nist_grand_synthesis, prediction_quality |
| NIST_Splitting.v | 14 | nist_splitting_He, our_delta_He, he_close_to_nist |
| NeuralNet.v | 18 | weights (list Q), biases (Q), activations (Q) |
| NonLocalSpectrum.v | 11 | mean_field, trace_mf, trace_sq_mf, locality_comparison |
| ODE.v | 22 | state trajectories (Q-valued) |
| OS1Closure.v | 14 |  |
| OS2Closure.v | 10 |  |
| OS3Closure.v | 11 |  |
| OTSynthesis.v | 9 | is_dual_feasible, dual_objective, KR_objective |
| OnsagerCondition.v | 11 | sinh_Q, onsager_residual, beta_c bisection |
| OperatorProcess.v | 13 | ProcessOp, shift_op, mult_op, koopman, transfer_op |
| OscillatorCharPoly.v | 13 | elem_sym_e2, elem_sym_e4, disc_formula (Newton's identities) |
| OscillatorComparison.v | 11 | Box (path graph) and oscillator trace values |
| OscillatorCorrection.v | 8 | E_oscillator (exact energy levels E_n = n + 1/2) |
| OscillatorFiniteSize.v | 11 | E0_K2, E0_K4_approx (ground state energy approximations) |
| OscillatorRational.v | 16 | osc_tr2, osc_tr4, osc_tr6 (trace of H^2, H^4, H^6 for oscill |
| OscillatorSynthesis.v | 7 | Traces, char poly, finite-size energy (all oscillator result |
| OscillatorTraces.v | 15 | osc_tr_2, osc_tr_4 (tr(X^2), tr(X^4) for adjacency matrix) |
| PadeApprox.v | 12 | Padé numerator P(x), denominator Q(x), rational approximant |
| PadeScreeningSynthesis.v | 6 | Padé approximant, Z_eff, Hamiltonian, screening model |
| PartitionHigherM.v | 14 | Z_at_M, transfer eigenvalues, gap at higher M |
| PathIntegralUnification.v | 3 |  |
| PeriodicTableSynthesis.v | 8 | H_full Hamiltonian, kinetic/potential split, atomic_gap, Z-s |
| PeriodicTableTridiag.v | 12 | kinetic matrix, coulomb_potential, H_full Hamiltonian |
| PeriodicTridiag.v | 10 | Periodic tridiag definition, trace comparison, ring vs chain |
| PerronFrobenius.v | 20 | nonneg_mat, positive_mat, pf_eigenvalue_process, golden_pf_p |
| PerronFrobeniusSynthesis.v | 9 | two_routes_agree, spectral_gap_process |
| PhaseCircuit.v | 12 | S_gate_4, Z_gate_4, I_gate_4 as 4x4 diagonal matrices |
| PhaseTransitionSynthesis.v | 7 | all models compared, universality classes |
| PiArchimedes.v | 11 | archimedes_s, archimedes_n, inscribed polygon side² |
| PiBBP.v | 10 | bbp_term, pi_bbp, geometric convergence |
| PiBasel.v | 14 | zeta2_partial, sqrt_newton, pi_basel |
| PiConnections.v | 6 | beta_0_upgraded, pi_in_gauge, pi_in_ising |
| PiConvergenceRate.v | 13 | process distances, rate classification |
| PiDimensional.v | 14 |  |
| PiFromArea.v | 12 |  |
| PiFromDistinction.v | 8 | distinction_sides, natural_exponent, binary_implies_quadrati |
| PiFromPrimes.v | 13 | contribution per prime, two routes to π, dominance |
| PiGaussCircle.v | 12 | count_row, count_all, lattice_count, pi_lattice |
| PiGaussian.v | 9 | exp_taylor_q, gaussian_term, gaussian_sum |
| PiLeibniz.v | 14 | leibniz_sum, pi_leibniz, oscillation, convergence |
| PiLp.v | 15 | Z_pow, lp_inside, lp_lattice_count, lp_volume |
| PiMachin.v | 13 | arctan_partial, pi_machin, convergence rate |
| PiOriginsSynthesis.v | 6 | all Pi origin files united |
| PiRandomWalk.v | 11 | binomial, return_prob, pi_walk |
| PiSynthesis.v | 4 | four formulas compared, process classification |
| PiWalkAreaSynthesis.v | 10 |  |
| PottsTransfer.v | 9 | potts_transfer, potts3_lambda, Z_potts3, potts3_energy |
| Primes.v | 21 | natural numbers |
| ProcessAlgebraSynthesis.v | 1 |  |
| ProcessBornRuleUnified.v | 5 |  |
| ProcessClassification.v | 12 | sft_process_equiv, classification_level, process_refines_ent |
| ProcessCompactness.v | 5 |  |
| ProcessConnection.v | 7 |  |
| ProcessContinuity.v | 4 |  |
| ProcessDiscreteOperator.v | 9 |  |
| ProcessDistribution.v | 9 |  |
| ProcessEmergentQuantization.v | 6 |  |
| ProcessEntanglementH.v | 10 |  |
| ProcessHilbert.v | 21 |  |
| ProcessHilbertSynthesis.v | 9 |  |
| ProcessIntegration.v | 6 |  |
| ProcessLatticeCoulomb.v | 7 |  |
| ProcessLatticeDispersion.v | 7 |  |
| ProcessLebesgue.v | 4 |  |
| ProcessManifold.v | 6 |  |
| ProcessMeasureSynthesis.v | 4 |  |
| ProcessMeasurementH.v | 13 |  |
| ProcessModule.v | 11 |  |
| ProcessOperatorF.v | 13 |  |
| ProcessOperatorH.v | 12 |  |
| ProcessOptimalTransport.v | 16 | is_distribution, TransportPlan, transport_cost |
| ProcessQMConcrete.v | 13 |  |
| ProcessRefinement.v | 12 | Process, process_eq, convergence_rate |
| ProcessRefinementSynthesis.v | 9 |  |
| ProcessRing.v | 19 |  |
| ProcessSpace.v | 6 |  |
| ProcessSubring.v | 10 |  |
| ProcessUncertainty.v | 17 |  |
| ProcessWheelerDeWitt.v | 6 |  |
| QFT4.v | 12 | qft4 power table, roots of unity mod 4, QFT matrix |
| QFT8Process.v | 15 | sqrt2_step (Newton iteration), omega8_real, norm_sq_error |
| QGCompleteSynthesis.v | 10 | qg_has_content, qg_comparison |
| QGConcreteComputation.v | 18 | graviton_E, graviton_mass_sq, planck_mass_sq, newton_G, alph |
| QGPathIntegral.v | 6 |  |
| QGSynthesis.v | 1 |  |
| QMUnification.v | 8 |  |
| QiPowerSeries.v | 21 |  |
| QuantumAlgSynthesis.v | 6 | Deutsch, QFT, Grover results unified |
| QuantumAlgSynthesis2.v | 10 | BV speedup, QFT8 convergence, Shor factoring |
| QuantumBounce.v | 10 | scale factor, bounce point, Hubble parameter |
| QuantumClassicalComparison.v | 12 | return probability, spreading ratio, asymmetry ratio |
| QuantumCosmology.v | 12 | scale factor lattice, cosmological constant, wave function |
| QuantumInterference.v | 14 | L-component amplitudes, classical probabilities, interferenc |
| QuantumWalkDef.v | 16 | hadamard_coin, amplitudes at K=1..3, norm_sq, probabilities |
| QuantumWalkExact.v | 15 | K=4 amplitudes at 5 positions, K=5 amplitudes at 6 positions |
| QuantumWalkSpreading.v | 15 | sigma2_classical, sigma2_quantum at K=1..7, ratio |
| QuantumWalkSynthesis.v | 8 | asymmetry, spreading, norm verification, return probability |
| QuaternionFromDistinction.v | 14 | quat_1, quat_i, quat_j, quat_k as 4x4 real matrices |
| QuaternionSynthesis.v | 8 | i^2, j^2, k^2, ij, ji verifications across all entries |
| R1_ReggeEinsteinConvergence.v | 10 |  |
| R2_EinsteinSynthesis.v | 1 |  |
| R2_ProcessEinsteinEq.v | 5 |  |
| R2_ProcessEinsteinSolutions.v | 6 |  |
| R2_ProcessSingularity.v | 9 |  |
| RGOTSynthesis.v | 4 | rg_ot_unified |
| RGOptimalTransport.v | 10 | rg_plan_4to2, rg_cost_4to2, entropy_uniform_2pt |
| RGTransportProcess.v | 11 | rg_step_local, coupling_local, rg_transport_cost |
| RandomWalkCycle.v | 9 | return_C3, return_C4, rw_C3_mat |
| RandomWalkLine.v | 12 | binomial, central_binom, return_line |
| RefinementEigenvalue.v | 11 |  |
| RefinementEntropy.v | 10 |  |
| RefinementHierarchy.v | 11 |  |
| RefinementIntegral.v | 11 |  |
| RefinementPi.v | 10 |  |
| RefinementSqrt.v | 13 |  |
| ReggeDictionary.v | 7 |  |
| ReggeSynthesis.v | 2 |  |
| ReggeTrajectory.v | 3 |  |
| ResolventSynthesis.v | 10 | resolvent properties, pole detection, eigenvalue connection |
| RingField.v | 20 | carrier set R, addition +, multiplication *, identity 0 and  |
| RydbergProcess.v | 18 | rydberg process, rydberg_correction, concrete correction val |
| RydbergSynthesis.v | 7 | rydberg energies, rydberg_correction, convergence bounds |
| SFTClassification.v | 10 | newton_identity_2x2, tr_pow_determines_spectrum, strictly_fi |
| SFTClassificationSynthesis.v | 9 | three_sft_classification, diag_traces_differ_same_top_entry |
| SFTEntropyGeneral.v | 16 | mat_pow, tr_pow, h_sft_process, even_shift matrix |
| SSHModel.v | 10 | Hopping parameters v (intra) and w (inter), winding number |
| SU3Attempt.v | 14 | SU(n) dimensions, Lie algebra decomposition, Gell-Mann trace |
| SU3Synthesis.v | 5 | Plane count, generator count, Cartan dimension |
| ScreeningFit.v | 11 | he_match, li_mismatch, honest_assessment |
| SharkovskiiCircle.v | 14 | cyclic rotations, doubling map, degree |
| SharkovskiiComposition.v | 12 | iterated function compositions, periodic orbit points |
| SharkovskiiConcrete.v | 15 |  |
| SharkovskiiContinuous.v | 14 | intervals, covering relations, fixed points |
| SharkovskiiCovering.v | 12 |  |
| SharkovskiiEntropy.v | 12 | entropy estimates, orbit growth rates |
| SharkovskiiExtensionsSynthesis.v | 8 | circle maps, higher-dim counterexamples, entropy hierarchy |
| SharkovskiiForcing.v | 15 |  |
| SharkovskiiGeneral.v | 14 | periodic orbits of all periods, Sharkovskii ordering |
| SharkovskiiGeneralSynthesis.v | 10 | all Sharkovskii components (Markov graph, forcing, concrete  |
| SharkovskiiGolden.v | 10 |  |
| SharkovskiiHigherDim.v | 10 | 2D maps (cyclic permutation, negation, shear) |
| SharkovskiiMarkov.v | 14 |  |
| SharkovskiiSynthesis.v | 8 |  |
| ShorFactor15.v | 15 | pow7_mod15 (modular exponentiation), period, factors |
| SimplicialHomology.v | 7 |  |
| SlaterBasis.v | 15 | Padé [2,2] approximant, STO-1s, STO-2s basis functions, latt |
| SlaterConvergence.v | 8 | Padé accuracy at finer lattice, error sequence, monotone imp |
| SlaterEigenvalue.v | 10 | Generalized eigenvalue E = F/S, 1-basis energy, secular equa |
| SlaterHelium.v | 10 | Z=2 nuclear attraction, electron repulsion J_11, total energ |
| SlaterKinetic.v | 12 | Discrete gradient, kinetic integral T_ab, kinetic energy |
| SlaterLithium.v | 8 | Z=3 nuclear, 1s and 2s orbital energies, Koopmans IP |
| SlaterMatrix.v | 10 | Fock matrix F = T + V, matrix elements F_11, F_12, F_22 |
| SlaterNuclear.v | 10 | Nuclear potential -Z/r, attraction integral V_ab, lattice Co |
| SlaterOverlap.v | 12 | Overlap matrix S_ab, self-overlap S_11, cross-overlap S_12 |
| SlaterSynthesis.v | 8 | H/He/Li energy hierarchy, convergence, exact Q computations |
| SpectralFlow.v | 14 |  |
| SpectralFlowGround.v | 15 | Newton √2 and √5 approximations, ground state λ₁(K) |
| SpectralFlowNewton.v | 15 | elementary symmetric polynomials e_k from trace powers p_m |
| SpectralFlowPhiPi.v | 12 | Newton √5 iteration, φ approximation, Fibonacci connection |
| SpectralFlowSynthesis.v | 10 | All spectral flow results unified |
| SpectralFlowTraces.v | 18 | tridiag_box, box matrices H2/H3/H4/H5, trace powers |
| SpectralGapBound.v | 9 | gap_lower_bound, convergence_rate, gershgorin_gap |
| SpectralGraphSynthesis.v | 9 | constant_vec, cheeger_bound, spectral_graph_synthesis |
| SpectralSynthesis.v | 1 |  |
| SpectrumConstants.v | 16 | Eigenvalues of tridiagonal T_K, fundamental constants (1, √2 |
| SpectrumReappearance.v | 13 | Eigenvalue λ_j(K) = 2cos(jπ/(K+1)), divisibility of K+1 |
| SpiralFibonacciConnection.v | 12 | fib_sum_sq_identity, cassini_identity, full_turn positions |
| SpiralGoldenRatio.v | 14 | fib_ratio_num, fib_ratio_den, phi_sq_error, r_sq ratios |
| SpiralProcess.v | 25 | fib_Z, spiral_dx, spiral_dy, spiral_x, spiral_y, spiral_r_sq |
| SpiralSynthesis.v | 7 | spiral_is_fibonacci, spiral_grows, spiral_golden, grand_spir |
| StandardModelCount.v | 10 | U(1) x SU(2) x SU(3) generator counts, SU(5) embedding |
| Statistics.v | 26 | data samples (lists of Q values) |
| StdlibExamples.v | 12 |  |
| StrictlyFiner.v | 14 | same_entropy_diff_process, process_distinguishes |
| SymbolicDynamics.v | 11 | tent_symbol, itinerary_at, golden_mean_allowed, h_golden_mea |
| SymbolicSynthesis.v | 8 | symbolic_grand_connection |
| SymmetryReduction.v | 14 | spin_flip, reflect, symmetry_orbits, block_projection |
| SymmetryReductionSynthesis.v | 6 | symmetry_bypasses_explosion, block_diag_works |
| T2_BifurcationTheory.v | 4 |  |
| T2_PhaseDiagram.v | 5 |  |
| T2_RGDynamics.v | 6 |  |
| TComplex.v | 19 |  |
| THigherOrder.v | 18 | list items + transformation function                         |
| TInt.v | 18 | integers (Z)                                                 |
| TMap.v | 31 |  |
| TOption.v | 14 | wrapped value (or absence/error)                             |
| TQueue.v | 14 |  |
| TSearch.v | 17 | list items + search criterion                                |
| TSet.v | 30 |  |
| TSort.v | 20 | list items                                                   |
| TStream.v | 14 |  |
| TTree.v | 23 |  |
| Tensor.v | 39 | 2D tensors (matrices), outer products |
| TextAnalysis.v | 16 | tokens (nat), documents (list nat), term frequencies (Q) |
| TheoremBundle.v | 14 |  |
| ThermodynamicComparison.v | 7 | plaquette_local, comparison_summary |
| ThermodynamicSynthesis.v | 3 | thermodynamics_complete |
| TimeSeries.v | 16 | observations (nat -> Q), windows (list Q) |
| TopoPhaseSynthesis.v | 1 |  |
| TopologicalDistinction.v | 7 | Topological vs trivial phases, boundary detection |
| TopologicalEntropy.v | 9 | tent_lap, h_top_tent, h_top_process, h_top_constants_values |
| TopologicalProcessRefinement.v | 10 | Concentrated vs uniform Berry curvature distributions |
| Topology.v | 19 | points in Q, subsets (Q -> Prop), open balls, functions Q -> |
| TopologySynthesis.v | 5 | Berry curvature, Chern number, topological distinction |
| TopologySynthesis2.v | 8 | Chern number, edge states, process refinement, Z2 invariant |
| TopologyUnification.v | 5 |  |
| TransferAlgebra.v | 17 | positive_matrix, trace_positive, trace_sq, gap_from_structur |
| TransferAsOperator.v | 8 |  |
| TransitionConcrete.v | 11 | G_{00}(K) at ε=0, ε=1/2, ε=1 for small K |
| TransitionFamily.v | 18 | M_eps, det_eps, trace_eps, discriminant_eps |
| TransitionPhases.v | 12 | is_dissipative_eps, is_critical_eps, is_expanding_eps, eigen |
| TransitionSynthesis.v | 9 | All results from TransitionFamily, TransitionPhases, GoldenC |
| TwoLoopMW.v | 8 |  |
| TwoLoopSynthesis.v | 5 |  |
| TwoLoopWeinberg.v | 9 |  |
| TwoParameterScreening.v | 13 | Z_eff with two Padé terms, He/Li parameter sets, constraints |
| TwoParameterSynthesis.v | 8 | Two-parameter Z_eff, variational convergence, unified verifi |
| UncertaintyBounds.v | 17 | apply_tridiag, tridiag_expectation (adjacency matrix expecta |
| UncertaintySynthesis.v | 9 | Tridiag expectation values, bound_uniform formula |
| UncertaintyTable.v | 11 | bound_uniform (K-1)/K formula for uniform state adjacency |
| VariationalFit.v | 11 | NIST target energies, grid search, energy convergence |
| VariationalProcess.v | 12 | ln_approx, bernoulli_entropy, measure_entropy, variational |
| VariationalSynthesis.v | 8 | variational_grand_synthesis |
| VectorSpace.v | 27 | vectors (abstract carrier) |
| VerificationTable.v | 9 | concrete checks across Ising, random walks, Fibonacci |
| WassersteinConvergence.v | 6 | refinement_plan_2to4, refinement_plan_4to8 |
| WassersteinProcess.v | 12 | plan_cost_at_K, transpose_plan, W1 metric properties |
| WassersteinRefinement.v | 7 | refinement_cost, total_refinement |
| Z2Invariant.v | 11 | Sign products at TRIM points, Z2 parity |
| ZetaLeibnizUnification.v | 12 | zeta(2) partial sums, Leibniz partial sums, Wallis partial p |
| ZetaPeriodicOrbits.v | 18 | orbit_count, mobius_coefficient, prime_orbit_count |
| ZetaSynthesis.v | 6 | zeta_classifies, orbit_spectrum_equivalent |

## src/stdlib/complexity (15 files, 185 Qed)

| File | Qed | Description |
|------|-----|-------------|
| BasinFraction.v | 14 | basin fractions (Q values), critical/subcritical thresholds |
| BranchingFactor.v | 13 | multiplicative cost (b^n), additive cost (c*m), IVT cost (n) |
| ClusteringSynthesis.v | 10 | solution clustering, near/far search, combined model |
| ComplexitySynthesis.v | 10 | all five complexity directions unified |
| ForwardBackward.v | 18 | forward cost (exponential), backward cost (linear) |
| ForwardBackwardSynthesis.v | 11 | forward cost, backward cost, branching factor, IVT bridge |
| Informativeness.v | 15 | search space, informativeness (bits per query), search cost |
| InformativenessIVT.v | 11 | bisection steps, brute force cost, efficiency ratio |
| InformativenessSynthesis.v | 10 | informativeness, IVT bisection, search cost |
| IsingComplexity.v | 9 | SAT decay rate, Ising decay rate, correlation length |
| LandscapeSynthesis.v | 10 | landscape zones, basin fractions, combined landscape model |
| LandscapeZones.v | 14 | landscape zones (Gradient, Plateau, Trap) |
| NearFarSearch.v | 11 | Ramanujan cost (linear), normal cost (exponential) |
| SharkComplexity.v | 13 | dynamical system types (interval, circle), search complexity |
| SolutionClustering.v | 16 | Hamming distance, ball volume, near/far success rates |

## src/stdlib/foundations (10 files, 113 Qed)

| File | Qed | Description |
|------|-----|-------------|
| BoltzmannProcess.v | 14 | T_bp matrix, symmetric stochastic kernel *) |
| CircleOpened.v | 10 | dependency chain as nat steps *) |
| CircleOpenedSynthesis.v | 7 | grand synthesis of nailed sets + distinction prior + depende |
| DistinctionPrior.v | 10 | distinction process starts at 0, natural nail selection *) |
| DoublyStochastic.v | 14 | T_distinction matrix, doubly stochastic kernel *) |
| MajorizationSchur.v | 18 | apply_T mixing operator, ln_pade approximation, S2 entropy * |
| NailedSets.v | 12 | NailedSet inductive type, three interpretations *) |
| NailedSetsSynthesis.v | 7 | Boltzmann process + nailed set combination *) |
| SecondLaw.v | 12 | second law of thermodynamics from doubly stochastic mixing * |
| SecondLawGrandSynthesis.v | 9 | grand synthesis of distinction dynamics + second law *) |

## src/stdlib/graph (9 files, 96 Qed)

| File | Qed | Description |
|------|-----|-------------|
| AndersonModel.v | 17 |  |
| AndersonSynthesis.v | 7 |  |
| GraphClassification.v | 12 |  |
| GraphFoundationSynthesis.v | 7 |  |
| GraphPhysicsSynthesis.v | 7 |  |
| GraphPropagator.v | 14 |  |
| GraphZoo.v | 16 |  |
| PropagatorSynthesis.v | 4 |  |
| SpectralEntropy.v | 12 |  |

## src/stdlib/heisenberg (18 files, 220 Qed)

| File | Qed | Description |
|------|-----|-------------|
| BandwidthUncertainty.v | 16 | max_uncertainty, hbar_eff, bandwidth_monotone |
| BinaryHeisenbergSynthesis.v | 6 | binary_heisenberg_synthesis, eight_domains, heisenberg_is_in |
| BitOperators.v | 13 | bit_of, bit_op, bit decomposition lemmas, reconstruction lem |
| BlockMeasurement.v | 18 | block_position, effective_sites, block_comm_max, block_dxdp |
| ClassicalLimit.v | 10 | classical_limit, quantum_limit, ratio, synthesis |
| CommutatorBits.v | 12 | bit_comm_max, total_bound_16, per-bit commutator values |
| DimensionIndependence.v | 13 | tr_comm_sq_1d/2d/3d, total_sites, rms_per_site |
| DistinctionCost.v | 13 | distinction_cost, total_cost, per-bit average, fine vs coars |
| GraphUncertainty.v | 17 | adj_chain_entry, adj_cycle_entry, adj_complete_entry, tr_A2, |
| GraphUncertaintySynthesis.v | 8 | graph_grand, topology_orders_uncertainty, edge_uncertainty_l |
| HeisenbergGrandSynthesis.v | 14 | heisenberg_grand, five_discoveries, seven_domains |
| InformationUncertainty.v | 9 | position_bits_16, block_uncertainty_16, cost_per_bit_16 |
| KineticCommutator.v | 13 | X_op, P_op, adj_chain, laplacian, commutator entries |
| KineticCommutatorSynthesis.v | 8 | kinetic_commutator_grand, operator_summary, laplacian_struct |
| RGUncertaintyFlow.v | 15 | hbar_flow, rg_step_ratio, hbar_drop |
| ResolutionUncertainty.v | 12 | resolution, eff_hbar, tradeoff_product, capacity |
| UncertaintyBand.v | 15 | tr_comm_sq, mean_square_formula, bandwidth |
| UncertaintyBandSynthesis.v | 8 | band_grand, scaling_summary, convergence_to_half |

## src/stdlib/molecule (8 files, 87 Qed)

| File | Qed | Description |
|------|-----|-------------|
| BindingProcess.v | 13 | bond_exists, R_equilibrium, binding_depth |
| H2Comparison.v | 7 | H2_our, H2_exact, H2_HF |
| H2Molecule.v | 13 | E_H2 (energy at R_tenth), H2_dissociation |
| H2Plus.v | 14 | H_AA, H_AB_full, E_bonding, E_antibonding |
| H2PlusCurve.v | 7 | E_H2plus (energy at R_tenth), dissociation_energy |
| MoleculeSynthesis.v | 10 | molecule_synthesis (8-conjunct theorem) |
| TwoCenterIntegrals.v | 14 | s_pade, overlap_AB, kinetic_AB, nuclear_AB, nuclear_AA_B, |
| TwoCenterVerify.v | 9 | overlap_rational, kinetic_rational, nuclear_rational, |

## src/stdlib/qchem (25 files, 281 Qed)

| File | Qed | Description |
|------|-----|-------------|
| BCSCondensate.v | 10 | condensation energy E_cond, critical temperature T_c |
| BCSGap.v | 11 | Pade approximant to exp(-x), BCS gap formula |
| BCSSynthesis.v | 9 | Cooper pairs, gap equation, transfer matrix, condensation |
| BCSTransferMatrix.v | 10 | T_BCS = [[epsilon, delta],[delta, -epsilon]], eigenvalues |
| CooperPair.v | 13 | V_phonon (attraction), N_F (density of states), pair energy, |
| G2Atomization.v | 12 | D_e for H2, LiH — energy to dissociate into atoms |
| G2Energies.v | 15 | total energies E_H, E_He, E_Li, E_H2, E_LiH, E_HeH_plus, E_H |
| G2ErrorAnalysis.v | 11 | our computed energies, NIST references, errors |
| G2IonizationEnergy.v | 11 | IE_H, IE_He, IE_Li — first ionization energies |
| G2Synthesis.v | 10 | energies, atomization, errors, ionization from A1-A4 |
| GrapheneDOS.v | 12 | DOS proportional to |E| near Dirac point, carrier density |
| GrapheneSynthesis.v | 9 | lattice, transfer matrix, DOS, topology from C1-C4 |
| GrapheneTopology.v | 10 | Berry phase, winding number, BN gap from symmetry breaking |
| GrapheneTransfer.v | 10 | 2x2 graphene Hamiltonian, trace, determinant, eigenvalues |
| HFMolecule.v | 13 | bond distance R (in tenths of Bohr), energy E_HF_mol |
| HFSynthesis.v | 10 | He energy ladder, HF potential curve, J-integrals |
| HeCISynthesisQ.v | 10 | energy levels, correlation energy, basis error |
| HeEnergyLadder.v | 10 | E_1slater, E_HF_limit, E_exact energy values |
| HeJSynthesis.v | 10 | J_same, J_cross, h_one_electron computations |
| HeMultiSlater.v | 12 | exponents alpha_1=1, alpha_2=5/2; overlap S, Hamiltonian h |
| HeteronuclearIntegrals.v | 14 | orbital exponents alpha_H, alpha_F; bond distance R |
| HoneycombLattice.v | 11 | hopping t, coordination, bandwidth, Dirac velocity, sublatti |
| JCrossTerms.v | 15 | orbital exponent pairs (alpha_a, alpha_b) |
| JIntegralExact.v | 14 | orbital exponents (alpha), nuclear charges (Z) |
| PolarBond.v | 9 | atoms (H, F), electronegativity values chi |

## src/stdlib/qed (1 files, 11 Qed)

| File | Qed | Description |
|------|-----|-------------|
| SchwingerFirstOrder.v | 11 | alpha_em, pi approximations, Schwinger coefficient C1 *) |

## src/stdlib/qphysics (25 files, 287 Qed)

| File | Qed | Description |
|------|-----|-------------|
| AngularMomentum.v | 11 | angular_factor, degeneracy, selection rules, Gaunt coefficie |
| BohrModel.v | 12 | bohr_radius, orbital_speed, alpha_fine, E_n_Bohr, |
| ClebschGordanQ.v | 10 | cg_sq values, selection rule, sum rule, transition rates |
| ComparisonTable.v | 12 | comparison records for H, He, H-like, fine structure |
| CyclotomicQ.v | 11 | omega4_matrix, omega4_sq, omega2, cyclotomic observables |
| FineStructure.v | 12 | alpha_fine_sq, fine_correction, delta_E_2_half, |
| FundamentalIntegral.v | 12 | qfact, qpow, slater_integral, factorial values |
| GaussianVsSlater.v | 11 | slater stays in Q, gaussian needs sqrt(pi), overlap ratios |
| HeCIEigenvalue.v | 9 | eigenvalue bounds, variational improvement, PT2 estimate |
| HeCIMatrix.v | 12 | he_H_CI_11, he_H_CI_22, he_H_CI_12, CI matrix properties |
| HeCISynthesis.v | 7 | combined theorems from HeSlaterBasis through HeConvergenceRa |
| HeConvergenceRate.v | 7 | E_1STO, E_2STO, improvement rates, process view |
| HeCorrelationEnergy.v | 9 | correlation energy, sign, magnitude, fraction of total energ |
| HeCoulombIntegral.v | 14 | he_coulomb_J, he_coulomb_scaled, coulomb_repulsion propertie |
| HeHartreeFock.v | 13 | he_T_norm, he_V_norm, he_J_norm, he_E_HF, he_E_HF_value |
| HeSlaterBasis.v | 12 | he_alpha_1, he_alpha_2, overlap/kinetic/nuclear for He basis |
| HeliumNumbers.v | 15 | E_HF_He, J_He, T_He, ionization_energy_He, nist_comparison |
| HydrogenNumbers.v | 15 | E_1, E_2, E_3, lyman_alpha, balmer_alpha, rydberg terms, |
| IrrationalsClassification.v | 15 | IrrationalStatus, classification of 11 constants, e_process |
| LithiumNumbers.v | 12 | E_Li_1s, E_Li_2s, IE_Li_Koopmans, Li_plus_energy |
| QEigenvalueTheorem.v | 14 | char_poly coefficients, hydrogen 1s energy, discriminant |
| QMatrixElements.v | 13 | overlap_s, kinetic_s, nuclear_s, ee_F0_1s, overlap_p |
| QPhysicsGrandSynthesis.v | 8 | combined theorems from matrix elements through number table |
| QPhysicsProcesses.v | 13 | e_process, sqrt2_process, ln2_process, pi_process, phi_proce |
| QPhysicsTheoremSynthesis.v | 8 | matrix elements in Q, eigenvalues algebraic, angular factors |

## src/stdlib/quantum (6 files, 67 Qed)

| File | Qed | Description |
|------|-----|-------------|
| ErrorCorrectionQ.v | 12 | stabilizer matrices for 3-qubit repetition code, code distan |
| GroverSpectralQ.v | 15 | diffusion operator D, oracle operator O, spectral properties |
| QuantumClassicalMapQ.v | 10 | lattice sites, transfer matrix as propagator, gap-speedup co |
| QuantumSynthesisQ.v | 8 | gates + Grover + error correction + simulation unified |
| QubitQ.v | 12 | Pauli X, Pauli Z, unnormalized Hadamard matrix entries |
| SimulationClassQ.v | 10 | spectral gap, simulation complexity class |

## src/stdlib/topology (6 files, 77 Qed)

| File | Qed | Description |
|------|-----|-------------|
| BerryPhaseT.v | 12 | Zak phase (1D), Berry phase relation to Chern number |
| ChernNumberT.v | 15 | mass parameter M, Chern number C, chiral edge count |
| EdgeStatesT.v | 12 | edge state count, perturbation stability |
| HallConductanceT.v | 10 | Chern number C, Hall conductance sigma_xy = C * e^2/h |
| SSHModelT.v | 18 | hopping amplitudes t1, t2; SSH Hamiltonian matrix entries |
| TopologySynthesisT.v | 10 | SSH + Chern + Hall + Berry unified framework |

## src/stdlib/trading (31 files, 551 Qed)

| File | Qed | Description |
|------|-----|-------------|
| AlphaClassification.v | 11 | AlphaType inductive, classify_alpha, decay thresholds; |
| AlphaFiniteSize.v | 14 | alpha process, decay parameter, qpow; |
| AlphaSynthesis.v | 8 | alpha process, classification, decay thresholds; |
| CauchyCriterion.v | 18 | PnL sequences, epsilon tolerance, convergence windows |
| ControlStability.v | 20 | deviation values dV, Lyapunov function (dV^2), stability win |
| ConvexRisk.v | 21 | variance, correlation, portfolio size K |
| CorrMatrix.v | 25 |  |
| EigenvalueProcess.v | 21 |  |
| EntropyMarket.v | 25 |  |
| FiniteSizePortfolio.v | 18 | portfolio size K, sample count N, noise fraction, MP thresho |
| FundingMeanReversion.v | 14 | funding rates, decay parameters, equilibrium values; |
| GameTheoryTrading.v | 23 | adoption rates, profit decay, strategy rotation; |
| InterferenceSignals.v | 20 | signals (value, timeframe), timeframe groups; |
| IsingMarketMap.v | 16 | transfer matrices, eigenvalues, momentum parameter; |
| IsingMarketSynthesis.v | 10 | transfer matrix, partition function, eigenvalue regimes; |
| KellyOptimal.v | 15 | win probability p, odds b, fraction f, growth rate |
| MarchenkoPasturFilter.v | 16 | eigenvalues, MP thresholds, Newton sqrt iterations; |
| MarketHeisenberg.v | 11 | gap-memory trade-off, uncertainty product, analogy table; |
| MarketPartitionFunction.v | 10 | partition function Z, correction terms, qpow; |
| MarketUncertainty.v | 17 | market_gap, market_memory_param, uncertainty_product; |
| MarketUncertaintySynthesis.v | 7 | uncertainty product, Heisenberg analogy, bounds; |
| OrderBookAutomata.v | 18 | book states (BidHeavy/Balanced/AskHeavy), trade types; |
| OrderBookModel.v | 26 |  |
| PhaseDetector.v | 15 | variance ratios, market phases; |
| PriceDynamicsODE.v | 23 | prices, forcing terms, Lipschitz constants; |
| SpectralFlowMarket.v | 25 |  |
| TimeSeriesQ.v | 25 |  |
| TokenGraph.v | 17 | tokens, trade volumes, adjacency weights; |
| TransferMatrixPrice.v | 21 | 2x2 transition matrices, eigenvalues, state vectors; |
| VolatilitySpectral.v | 19 | variance (short/long window), ratio, regime classification |
| ZeroGateTrading.v | 22 | signals, entropy directions, stress levels, convergence rate |

## src/zeta (30 files, 683 Qed)

| File | Qed | Description |
|------|-----|-------------|
| ApproximateZeros.v | 34 |  |
| ArithmeticCommutator.v | 15 |  |
| ArithmeticHeisenbergSynthesis.v | 10 |  |
| ComplexZeta.v | 29 | complex s = σ + it, partial sums ζ_N(s) |
| ContractionZeros.v | 43 |  |
| DivisibilityGraph.v | 19 |  |
| EulerExtension.v | 36 |  |
| EulerProduct.v | 26 |  |
| ExplicitFormula.v | 28 | zero contribution x^β, PNT error, explicit formula |
| FunctionalEquation.v | 13 |  |
| LeeYangAnalogy.v | 12 |  |
| LiCoefficients.v | 35 | binomial coefficients, Li modulus |1-1/ρ|², λ_n bounds |
| LiProcess.v | 22 | λ_n^{(K)} at each level, process over zeros |
| LogZeta.v | 30 | log series, prime sums, log ζ decomposition |
| MobiusSpin.v | 20 |  |
| PartialSumZeros.v | 23 | zeros of ζ_N(s) = 1 + 1/2^s + ... + 1/N^s |
| PrimeCountingCritical.v | 13 |  |
| PrimeSumBounds.v | 27 | prime counting, prime reciprocal sum, Chebyshev θ/ψ |
| RH_FinalAssessment.v | 16 | what is proved, what is not, the honest gap |
| RH_Phase1_Synthesis.v | 13 | zero-free region, squeeze, P4 constructive RH |
| RH_Phase2_Synthesis.v | 22 | three faces of RH, unconditional results, gap analysis |
| RH_Statement.v | 8 |  |
| TrigInequality.v | 34 | rational numbers x, algebraic expressions |
| WeilPositivity.v | 22 | Weil matrix entries, PSD condition, eigenvalue bounds |
| ZeroCountingProcess.v | 33 | N(T) count, zero density in strips, average Re position |
| ZeroFreeRegion.v | 21 | ζ_N(σ+it), Mertens combination, pole/bound interplay |
| ZeroMigration.v | 28 | zero perturbation δ_K, migration path Re(ρ^{(K)}) |
| ZeroStructure.v | 12 |  |
| ZetaProcess.v | 25 |  |
| ZetaZeros.v | 14 |  |

---

## Summary

| Metric | Count |
|--------|-------|
| Files | 1283 |
| Qed | 19148 |
| Admitted | 0 |