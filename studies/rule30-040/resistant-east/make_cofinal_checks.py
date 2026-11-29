"""Generate separate bounded checks for the width-19 certificate."""
from math import ceil

count = ceil(3336 / 32)
print('import CofinalModel\n\nnamespace Rule30Submission.CofinalChecks')
print('open Rule30Submission.CofinalModel\nset_option Elab.async false\n')
for q in range(count):
    print(f'private theorem checked{q} : group {q} = true := by decide +kernel')
print(f'\ntheorem all_groups (q : Fin {count}) : group q = true := by')
print('  fin_cases q')
for q in range(count):
    print(f'  · exact checked{q}')
print('\nend Rule30Submission.CofinalChecks')
