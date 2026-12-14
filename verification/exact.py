from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from random import Random

if not __debug__:
    raise SystemExit("Use ordinary Python; assertions must be enabled.")

D = 3
PURE = (F(0), F(1))


def bernoulli_product(parameters):
    out = {}
    for a in product((0, 1), repeat=len(parameters)):
        p = F(1)
        for bit, q in zip(a, parameters):
            p *= q if bit else 1 - q
        if p:
            out[a] = p
    assert sum(out.values()) == 1
    return out


def mixture(components):
    out = defaultdict(F)
    assert sum(w for w, _ in components) == 1
    for weight, parameters in components:
        assert weight > 0
        for a, p in bernoulli_product(parameters).items():
            out[a] += weight * p
    assert sum(out.values()) == 1
    return dict(out)


def reset(z, player, prob_one):
    out = defaultdict(F)
    for a, weight in z.items():
        for action, conditional in ((0, 1 - prob_one), (1, prob_one)):
            if conditional:
                b = a[:player] + (action,) + a[player + 1:]
                out[b] += weight * conditional
    assert sum(out.values()) == 1
    return dict(out)


def marginal(z, j):
    return sum((p for a, p in z.items() if a[j]), F(0))


def expectation(z, f):
    return sum((p * f(a) for a, p in z.items()), F(0))


def bilinear(table, row, col):
    return sum((table[i][j] * (row if i else 1-row) * (col if j else 1-col)
                for i, j in product((0, 1), repeat=2)), F(0))


def check(n, tables, z):
    edges = tuple(sorted(tables))
    left = {e: n + b for b, e in enumerate(edges)}
    degree = {i: sum(e[0] == i for e in edges) for i in range(n)}
    assert max(degree.values()) <= D
    assert sum(z.values()) == 1 and all(len(a) == n + len(edges) for a in z)

    def edge_pay(a, e):
        return tables[e][a[e[0]]][a[left[e]]]

    def right_pay(a, i):
        return sum((edge_pay(a, e) for e in edges if e[0] == i), F(0)) / D

    def left_pay(a, e):
        return 1 - edge_pay(a, e)/D

    def cost(a, e):
        return a[left[e]] - a[e[1]]

    for a in z:
        rs = [right_pay(a, i) for i in range(n)]
        ls = [left_pay(a, e) for e in edges]
        assert all(0 <= u <= 1 for u in rs + ls)
        assert sum(rs + ls) == len(edges)
        assert sum(rs) + sum(u-1 for u in ls) == 0

    q = [marginal(z, j) for j in range(n)]
    p = {e: marginal(z, left[e]) for e in edges}
    w = {e: expectation(z, lambda a: edge_pay(a, e)) for e in edges}
    nu = max((abs(expectation(z, lambda a: cost(a, e))) for e in edges),
             default=F(0))
    left_errors = {}
    right_errors = {}
    correlated_payoff = 0
    for e in edges:
        i, j = e
        assert expectation(z, lambda a: cost(a, e)) == p[e] - q[j]
        assert abs(p[e] - q[j]) <= nu
        z_new = reset(z, left[e], q[j])
        assert expectation(z_new, lambda a: cost(a, e)) == 0
        # Any independent arbitrary reset probability r has signed costs
        # r-q[j] and q[j]-r, so q[j] is the entire safe CCE set on this copy.
        for r in PURE + (F(1, 3),):
            z_other = reset(z, left[e], r)
            assert expectation(z_other, lambda a: cost(a, e)) == r-q[j]
        assert D*(1-expectation(z_new, lambda a: left_pay(a, e))) == (
            bilinear(tables[e], q[i], q[j]))
        left_errors[e] = (expectation(z_new, lambda a: left_pay(a, e))
                          - expectation(z, lambda a: left_pay(a, e)))
        correlated_payoff += (w[e] != bilinear(tables[e], q[i], p[e]))

    for i in range(n):
        for s in PURE:
            z_new = reset(z, i, s)
            assert D*expectation(z_new, lambda a: right_pay(a, i)) == sum(
                (bilinear(tables[e], s, p[e]) for e in edges if e[0] == i), F(0))
            right_errors[i, s] = (expectation(z_new, lambda a: right_pay(a, i))
                                  - expectation(z, lambda a: right_pay(a, i)))
    # The CCE inequalities for all mixed right deviations are equivalent
    # to these two pure endpoint checks, and the safe left reset is unique.
    epsilon = max([F(0)] + list(left_errors.values()) + list(right_errors.values()))

    for e in edges:
        i, j = e
        assert w[e] <= bilinear(tables[e], q[i], q[j]) + D*epsilon
    max_regret = F(0)
    for i in range(n):
        outgoing = tuple(e for e in edges if e[0] == i)
        original = sum((bilinear(tables[e], q[i], q[e[1]]) for e in outgoing), F(0))
        for s in PURE + (F(2, 7),):
            proposed = sum((bilinear(tables[e], s, q[e[1]]) for e in outgoing), F(0))
            expected_copy = sum((bilinear(tables[e], s, p[e]) for e in outgoing), F(0))
            assert expected_copy >= proposed - 2*degree[i]*nu
            assert sum((w[e] for e in outgoing), F(0)) >= expected_copy-D*epsilon
            assert proposed-original <= D*(degree[i]+1)*epsilon + 2*degree[i]*nu
            assert proposed-original <= 12*epsilon+6*nu
            max_regret = max(max_regret, proposed-original)
    return epsilon, nu, max_regret, correlated_payoff


def main():
    match = ((F(1), F(0)), (F(0), F(1)))
    mismatch = ((F(0), F(1)), (F(1), F(0)))
    tiny = {(0, 1): match, (1, 0): mismatch}
    # Product lift of matching-pennies equilibrium verifies exact zero errors.
    result = check(2, tiny, bernoulli_product([F(1, 2)]*4))
    assert result == (0, 0, 0, 0)
    # Genuine correlation: perfect agreement across all actions, identical
    # marginals, but W_01=1 differs from product payoff 1/2.
    result = check(2, tiny, mixture([
        (F(1, 2), [F(0)]*4),
        (F(1, 2), [F(1)]*4),
    ]))
    assert result == (F(1, 6), 0, 0, 2)
    # Here the direct regret in the decoded game is nonzero and the cost
    # slack is exhausted. This checks a nontrivial loss-side transfer.
    z = mixture([
        (F(2, 3), [F(1), F(0), F(1), F(0)]),
        (F(1, 3), [F(0), F(1), F(0), F(1)]),
    ])
    epsilon, nu, decoded, correlated = check(2, tiny, z)
    assert nu == F(2, 3) - F(1, 3)
    assert epsilon > 0 and decoded > 0 and correlated > 0

    rng = Random(20261214)
    edges = tuple(e for neighbor in (1, 2, 3) for e in ((0, neighbor), (neighbor, 0)))
    genuine = 0
    for _ in range(24):
        tables = {e: tuple(tuple(F(rng.randrange(9), 8) for _ in range(2))
                           for _ in range(2)) for e in edges}
        parameters = [[F(rng.randrange(7), 6) for _ in range(10)] for _ in range(3)]
        # Force one matching edge with distinct conditional means in each
        # component. Its covariance and non-product payoff are then positive.
        tables[0, 1] = match
        for component, value in zip(parameters, (F(0), F(1), F(1, 2))):
            component[0] = component[4] = value
        z = mixture([(F(1, 6), parameters[0]), (F(1, 3), parameters[1]),
                     (F(1, 2), parameters[2])])
        genuine += bool(check(4, tables, z)[3])
    assert genuine == 24
    print(f"PASS: 3 exact fixtures and 24 degree-three mixtures; "
          f"{genuine} random fixtures have non-product pair payoffs")


if __name__ == "__main__":
    main()
