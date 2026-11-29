"""Preserve check.py; derive a version that exports every exact comparison."""
from pathlib import Path

root = Path(__file__).resolve().parent
source = (root / 'check.py').read_text()
source = source.replace('\nout=[]\n', '\nout=[]\ncomparisons=[]\n', 1)
needle = '                checked+=1\n'
replacement = """                comparisons.append(dict(a=a,b=b,V=v,W=w,
                    first_cycle_type=typ(x),second_cycle_type=typ(y),
                    direct_numerator=direct.numerator,direct_denominator=direct.denominator,
                    formula_numerator=indirect.numerator,formula_denominator=indirect.denominator,
                    passed=direct==indirect))
                checked+=1
"""
assert source.count(needle) == 1
source = source.replace(needle, replacement, 1)
needle = "'total_character_class_checks':sum(t['class_pairs'] for t in out)"
assert source.count(needle) == 1
source = source.replace(needle, needle + ",'comparisons':comparisons", 1)
(root / 'check-detailed.py').write_text(source)
