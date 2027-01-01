import Final

open JuilletDiamond

-- Exact original results and all square extension declarations.
#check stochastic_diamond_order
#check stochastic_exact_law_realization
#check stochastic_no_markov_laws
#check diatomic_diamond_order
#check actualShadow_interval_unique
#check martingale_exact_law_realization
#check martingale_no_markov_laws
#check stochastic_square_probability
#check square_stochastic
#check stochastic_square_coupling
#check stochastic_square_no_markov
#check dc_square_probability
#check dc_square_centered
#check dc_square_order_actual
#check dc_square_coupling
#check dc_square_no_markov

#print axioms stochastic_diamond_order
#print axioms stochastic_exact_law_realization
#print axioms stochastic_no_markov_laws
#print axioms diatomic_diamond_order
#print axioms actualShadow_interval_unique
#print axioms martingale_exact_law_realization
#print axioms martingale_no_markov_laws
#print axioms stochastic_square_probability
#print axioms square_stochastic
#print axioms stochastic_square_coupling
#print axioms stochastic_square_no_markov
#print axioms dc_square_probability
#print axioms dc_square_centered
#print axioms dc_square_order_actual
#print axioms dc_square_coupling
#print axioms dc_square_no_markov

-- Supporting kernel-checked declarations.
#print axioms s_no_increasing_markov
#print axioms m_no_markov_martingale
#print axioms joint_martingale_iff_natural
#print axioms AtomPartition.ofPointMasses
#print axioms AtomPartition.ofLaw
#print axioms naturalMartingale_origin_terminal
#print axioms atomic_interval_eq3
#print axioms shadowW_certificate
#print axioms shadow_interval_unique
#print axioms shadow_measure_certificate
#print axioms subWeights_representation
#print axioms thetaPlan_cost

