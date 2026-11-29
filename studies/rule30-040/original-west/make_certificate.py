"""Reproduce the original western packet using only the genuine launch prefix."""

def certificate(onset, period, horizon):
    if onset < 0 or period <= 0 or horizon < 1:
        raise ValueError('Expected T >= 0, P >= 1 and H >= 1')
    count = min(onset + period, horizon)
    row = 1
    prefix = []
    for age in range(count):
        prefix.append((row >> age) & 1)
        if age + 1 < count:
            row = (row << 2) ^ ((row << 1) | row)
    drive_bits = east_bits = east_row = 0
    for age in range(horizon):
        index = age if age < onset else onset + (age - onset) % period
        drive = prefix[index]
        drive_bits |= drive << age
        east_bits |= (east_row & 1) << age
        east_row = ((east_row << 1) | drive) ^ (east_row | (east_row >> 1))
    east, column = east_bits, drive_bits
    western_bits = 0
    for depth in range(horizon):
        western_bits |= (column & 1) << depth
        east, column = column, (column >> 1) ^ (column | east)
    return drive_bits, east_bits, western_bits


if __name__ == '__main__':
    import argparse
    import json
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('onset', type=int)
    parser.add_argument('period', type=int)
    parser.add_argument('horizon', type=int)
    args = parser.parse_args()
    drive, east, west = certificate(args.onset, args.period, args.horizon)
    extra_black = west & ~1
    first = (extra_black & -extra_black).bit_length() - 1 if extra_black else None
    print(json.dumps({'T': args.onset, 'P': args.period, 'H': args.horizon,
                      'last_genuine_reading': min(args.onset + args.period, args.horizon) - 1,
                      'first_extra_black_depth': first,
                      'C': hex(drive), 'E': hex(east), 'W': hex(west)}, indent=2))
