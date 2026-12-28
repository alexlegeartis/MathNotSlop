"""Regression tests for the generic-link bibliography rule."""
import unittest
from check_bibliography import generic_link_label


class GenericLinkLabelTest(unittest.TestCase):
    def test_generic_labels(self):
        for value in (
            r"\href{https://example.org}{Online version}",
            r"\href{https://example.org}{ FULL  text }",
            r"\href{https://example.org}{\emph{{Online Version}}}",
        ):
            with self.subTest(value=value):
                self.assertTrue(generic_link_label(value))

    def test_scholarly_labels(self):
        for value in (
            r"\href{https://example.org}{Open online version of the book}",
            r"\href{https://doi.org/10.1/xyz}{\nolinkurl{doi:10.1/xyz}}",
            r"\href{https://arxiv.org/abs/123.4v2}{arXiv:123.4v2}",
            r"\href{https://example.org}{The full text of {Euclidean} geometry}",
        ):
            with self.subTest(value=value):
                self.assertFalse(generic_link_label(value))


if __name__ == "__main__":
    unittest.main()
