from functools import cache
from math import factorial
from sys import argv


def canonical(p, n, width):
    relabel = [None] * n
    out = []
    next_base = 0
    for card in p:
        block, offset = divmod(card, width)
        base = relabel[block]
        if base is None:
            base = relabel[block] = next_base
            next_base += width
        out.append(base + offset)
    return tuple(out)


def total_leaves(n, width):
    @cache
    def fn(n):
        if n == 1:
            return {tuple(range(width))}
        out = set()
        for l in range(1, n):
            r = n - l
            for a in fn(l):
                for b0 in fn(r):
                    b = tuple(x + l * width for x in b0)
                    out.add(a + b)
                    if r % l == 0:
                        k = r // l
                        p = (x for i, c in enumerate(a) for x in (c, *b[i * k:(i + 1) * k]))
                        out.add(canonical(p, n, width))
                    elif l % r == 0:
                        k = l // r
                        p = (x for i, c in enumerate(b) for x in (*a[i * k:(i + 1) * k], c))
                        out.add(canonical(p, n, width))
        return out
    return len(fn(n))

for n in range(2, int(argv[1]) + 1):
    row = [total_leaves(n, w) for w in range(1, n + 5)]
    print(n, row, 'saturated count:', factorial(n) * row[-1], flush=True)
