import Witness
import Zeros
import Alternation
import KX
import KXMajor

-- Main results: exact CDFs, star-transform definition and all original claims.
#check ExpStar.every_n_incomparable
#check ExpStar.four_open
#check ExpStar.crossing_grid
#check ExpStar.subsystem_equivalence
#check ExpStar.arbitrarily_many_zeros
#check ExpStar.strict_integer_pairs
#check ExpStar.kx_incomparable
#check ExpStar.kx_counterexample

#print axioms ExpStar.cdf_surject
#print axioms ExpStar.star_iff_scales
#print axioms ExpStar.ratesProd_pos
#print axioms ExpStar.normalized_deriv
#print axioms ExpStar.diffN_deriv
#print axioms ExpStar.endpoint_incomparable
#print axioms ExpStar.endpoint_products
#print axioms ExpStar.every_n_incomparable
#print axioms ExpStar.four_major
#print axioms ExpStar.four_distinct
#print axioms ExpStar.four_ratios
#print axioms ExpStar.four_incomparable
#print axioms ExpStar.four_open
#print axioms ExpStar.rates_ok
#print axioms ExpStar.cdf_ideal_bounds
#print axioms ExpStar.ideal_ratio_grid
#print axioms ExpStar.crossing_grid
#print axioms ExpStar.arbitrarily_many_zeros
#print axioms ExpStar.strict_integer_pairs
#print axioms ExpStar.kx_incomparable
#print axioms ExpStar.kx_counterexample
#print axioms StarEndpoint.ranti
#print axioms ExpStar.separated_star
#print axioms ExpStar.pair_ratio_necessary
#print axioms ExpStar.subsystem_equivalence
