from functools import cache


def merged(l, r, short_left):
    if short_left:
        k = len(r) // len(l)
        return tuple(l[j // (k + 1)] if j % (k + 1) == 0 else r[j - j // (k + 1) - 1] for j in range(len(l) + len(r)))
    k = len(l) // len(r)
    return tuple(r[j // (k + 1)] if j % (k + 1) == k else l[j - j // (k + 1)] for j in range(len(l) + len(r)))


@cache
def ordered(n, width):
    if n == 1:
        return (tuple(range(width)),)
    out = []
    for l in range(1, n):
        r = n - l
        for left in ordered(l, width):
            for unshifted in ordered(r, width):
                right = tuple(x + l * width for x in unshifted)
                out.append(left + right)
                if max(l, r) % min(l, r) == 0:
                    out.append(merged(left, right, l <= r))
    return tuple(out)


def canon(p, width):
    order = [x // width for x in p if x % width == 0]
    left = tuple(order.index(x // width) * width + x % width for x in p)
    return bytes(left), bytes(order)


forms = [dict(), dict()]
bad = [0, 0]
for p, q in zip(ordered(9, 6), ordered(9, 7), strict=True):
    kp, rp = canon(p, 6)
    kq, rq = canon(q, 7)
    adjust = tuple(rp.index(x) for x in rq)
    inverse = tuple(adjust.index(i) for i in range(9))
    if forms[0].setdefault(kp, (kq, adjust)) != (kq, adjust):
        bad[0] += 1
    if forms[1].setdefault(kq, (kp, inverse)) != (kp, inverse):
        bad[1] += 1
print(len(ordered(9, 6)), list(map(len, forms)), bad, flush=True)
