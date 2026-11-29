"""Find the earliest singleton center disagreement in a finite interval."""
import argparse
import json
from collections import deque


def find_witness(period, onset, through):
    if period < 1 or onset < 0 or through < onset:
        raise ValueError('Expected P >= 1 and 0 <= T <= through')
    offset = through + period
    row = 1 << offset
    readings = deque()
    for age in range(offset + 1):
        if age == onset:
            launch_row = row
        if age >= onset:
            current = (row >> offset) & 1
            if len(readings) == period:
                previous = readings.popleft()
                if current != previous:
                    depth = age - onset
                    actual_west = (launch_row >> (offset - depth)) & 1
                    return {'t': age - period, 't_plus_P': age, 'center_t': previous,
                            'center_t_plus_P': current, 'depth_at_T': depth,
                            'actual_west': actual_west, 'reconstructed_west': 1 - actual_west}
            readings.append(current)
        row = (row << 1) ^ (row | (row >> 1))
    return None


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('period', type=int)
    parser.add_argument('onset', type=int)
    parser.add_argument('--through', type=int, help='last earlier age tested, inclusive')
    args = parser.parse_args()
    through = args.through if args.through is not None else 2 * args.onset + 3 * args.period
    if args.period < 1 or args.onset < 0 or through < args.onset:
        parser.error('Expected P >= 1 and 0 <= T <= through')
    print(json.dumps({'P': args.period, 'T': args.onset, 'through': through,
                      'first_witness': find_witness(args.period, args.onset, through)}))
