"""Regression checks for the shared mathematical notation and LaTeX export."""

from pathlib import Path
import re
import unittest
import xml.etree.ElementTree as ET

import generate


class NotationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = {}
        for line in (generate.LIBRARY / 'lexicon.tsv').read_text().splitlines():
            category, marker, arity, template = line.split('\t')
            key = (category, marker, int(arity))
            if key in cls.rows:
                raise AssertionError(f'Duplicate lexicon key: {key}')
            cls.rows[key] = ET.fromstring('<math>' + template + '</math>')

    def test_all_templates_are_supported_and_slots_are_in_range(self):
        for key, root in self.rows.items():
            with self.subTest(key=key):
                generate.mathml(root)
                for element in root.iter():
                    if re.fullmatch('x[0-9]+', element.tag):
                        self.assertTrue(1 <= int(element.tag[1:]) <= key[2])

    def test_binomial_coefficient_does_not_become_a_fraction(self):
        root = self.rows['operator', 'natural_choose', 2]
        latex = generate.mathml(root)
        self.assertEqual(latex, r'\binom{#1}{#2}')
        stacked = ET.fromstring('<mfrac linethickness="0"><x1/><x2/></mfrac>')
        self.assertEqual(generate.mathml(stacked), r'\genfrac{}{}{0pt}{}{#1}{#2}')
        ordinary = ET.fromstring('<mfrac><x1/><x2/></mfrac>')
        self.assertEqual(generate.mathml(ordinary), r'\frac{#1}{#2}')

    def test_context_elision_preserves_the_mathematical_operands(self):
        # These constructors have different source argument orders; dropping
        # the ambient structure must not drop or exchange the point/ideal/map.
        expected_slots = {
            ('operator', 'quotient_ring', 2): ['x1', 'x2'],
            ('operator', 'quotient_module', 3): ['x2', 'x3'],
            ('operator', 'principal_quotient_frobenius', 3): ['x2', 'x3'],
            ('operator', 'group_kernel', 2): ['x1'],
            ('operator', 'open_neighbourhood_basis', 2): ['x2', 'x1'],
            ('operator', 'neighbourhoods_within', 3): ['x3', 'x1', 'x2'],
            ('operator', 'filter_trace', 3): ['x2', 'x3'],
            ('operator', 'induced_submodule', 3): ['x2', 'x3'],
            ('operator', 'transported_coordinates', 5): ['x5', 'x4'],
            ('operator', 'ordinal_tail', 2): ['x1', 'x2'],
        }
        for key, expected in expected_slots.items():
            with self.subTest(key=key):
                actual = [e.tag for e in self.rows[key].iter()
                          if re.fullmatch('x[0-9]+', e.tag)]
                self.assertEqual(actual, expected)

    def test_reviewed_notation_is_generated_instead_of_shadowed(self):
        source = generate.source_closure()
        latex = generate.notation(source)
        style = (generate.HERE / 'felix.sty').read_text()
        for command, arity in {
            'QuotientRing': 2, 'principalQuotientFrobenius': 3,
            'surrealAdd': 2, 'surrealNeg': 1, 'converse': 1,
            'realHalf': 0, 'realMapAdd': 3, 'realClosedInterval': 2,
            'uniformMapConverges': 4,
            'principalfilter': 2, 'subgroupStructure': 2,
        }.items():
            with self.subTest(command=command):
                self.assertIn('\\ProvideDocumentCommand{\\' + command + '}{'
                              + 'm' * arity + '}', latex)
                self.assertNotRegex(style, r'\\(?:newcommand|NewDocumentCommand)'
                                    + r'\{\\' + command + r'\}')


if __name__ == '__main__':
    unittest.main()
