import os

# LT[v]: bits of values < v ; bit for value u is 1 << (u - 1)
LT = [0] + [(1 << (v - 1)) - 1 for v in range(1, 10)]
PC = [bin(i).count("1") for i in range(256)]  # popcount for domain masks
STRUCT = {}  # n -> (peers, units, cell_units), shared across puzzles


def solve(n, givens, ineq):
    m = n * n
    full = (1 << n) - 1
    gt = [full & ~((1 << v) - 1) for v in range(10)]  # gt[v]: values > v

    struct = STRUCT.get(n)
    if struct is None:
        peers = []
        for i in range(m):
            r, c = divmod(i, n)
            ps = [r * n + j for j in range(n) if j != c]
            ps += [j * n + c for j in range(n) if j != r]
            peers.append(ps)
        units = [[r * n + c for c in range(n)] for r in range(n)] + \
                [[r * n + c for r in range(n)] for c in range(n)]
        # bitmask of the two units (row, column) each cell belongs to
        cell_units = [(1 << (i // n)) | (1 << (n + i % n))
                      for i in range(m)]
        struct = STRUCT[n] = (peers, units, cell_units)
    peers, units, cell_units = struct

    greater = [[] for _ in range(m)]  # greater[i]: cells that must exceed i
    lesser = [[] for _ in range(m)]   # lesser[i]: cells that must be below i
    touched = bytearray(m)
    for a, b in ineq:
        greater[a].append(b)
        lesser[b].append(a)
        touched[a] = touched[b] = 1

    dom0 = [full] * m
    for i, v in enumerate(givens):
        if v:
            dom0[i] = 1 << (v - 1)

    def propagate(dom, stack, peers=peers, greater=greater, lesser=lesser,
                  units=units, cell_units=cell_units, gt=gt, full=full,
                  m=m):
        inq = bytearray(m)
        dirty = 0
        for i in stack:
            inq[i] = 1
            dirty |= cell_units[i]
        while True:
            while stack:
                i = stack.pop()
                inq[i] = 0
                d = dom[i]
                if d == 0:
                    return False
                if d & (d - 1) == 0:
                    for p in peers[i]:
                        if dom[p] & d:
                            nd = dom[p] & ~d
                            if nd == 0:
                                return False
                            dom[p] = nd
                            dirty |= cell_units[p]
                            if not inq[p]:
                                inq[p] = 1
                                stack.append(p)
                gr = greater[i]
                le = lesser[i]
                if gr:
                    allow = gt[(d & -d).bit_length()]  # above min(i)
                    for j in gr:
                        if dom[j] & ~allow:
                            nd = dom[j] & allow
                            if nd == 0:
                                return False
                            dom[j] = nd
                            dirty |= cell_units[j]
                            if not inq[j]:
                                inq[j] = 1
                                stack.append(j)
                if le:
                    allow = LT[d.bit_length()]  # below max(i)
                    for j in le:
                        if dom[j] & ~allow:
                            nd = dom[j] & allow
                            if nd == 0:
                                return False
                            dom[j] = nd
                            dirty |= cell_units[j]
                            if not inq[j]:
                                inq[j] = 1
                                stack.append(j)
            # hidden singles: a value that fits in only one cell of a
            # row/column must go there; a value fitting nowhere fails.
            found = False
            while dirty:
                low = dirty & -dirty
                dirty ^= low
                unit = units[low.bit_length() - 1]
                once = twice = placed = 0
                pairs = []
                for i in unit:
                    d = dom[i]
                    twice |= once & d
                    once |= d
                    if d & (d - 1) == 0:
                        placed |= d
                    elif PC[d] == 2:
                        pairs.append(d)
                if once != full:
                    return False
                hs = once & ~twice & ~placed
                while hs:
                    bit = hs & -hs
                    hs ^= bit
                    for i in unit:
                        if dom[i] & bit:
                            if dom[i] != bit:
                                if dom[i] & (dom[i] - 1) == 0:
                                    return False
                                dom[i] = bit
                                dirty |= cell_units[i]
                                if not inq[i]:
                                    inq[i] = 1
                                    stack.append(i)
                                found = True
                            break
                    else:
                        return False
                # naked pairs: two cells holding the same two values
                # reserve them; strip them from the rest of the unit
                for x in range(len(pairs)):
                    pm = pairs[x]
                    if pairs.count(pm) == 2 and pairs.index(pm) == x:
                        for i in unit:
                            if dom[i] != pm and dom[i] & pm:
                                nd = dom[i] & ~pm
                                if nd == 0:
                                    return False
                                dom[i] = nd
                                dirty |= cell_units[i]
                                if not inq[i]:
                                    inq[i] = 1
                                    stack.append(i)
                                found = True
            if not found and not dirty:
                return True

    def search(dom, stack):
        if not propagate(dom, stack):
            return None
        # branch on the cell with fewest candidates (MRV), ties broken
        # by the most undecided peers / inequality neighbours
        best_cnt = 99
        for i in range(m):
            cnt = PC[dom[i]]
            if 1 < cnt < best_cnt:
                best_cnt = cnt
        if best_cnt == 99:
            return dom
        best = -1
        best_deg = -1
        for i in range(m):
            if PC[dom[i]] == best_cnt:
                deg = 0
                for p in peers[i]:
                    if dom[p] & (dom[p] - 1):
                        deg += 1
                for p in greater[i]:
                    if dom[p] & (dom[p] - 1):
                        deg += 2
                for p in lesser[i]:
                    if dom[p] & (dom[p] - 1):
                        deg += 2
                if deg > best_deg:
                    best_deg = deg
                    best = i
        # least-constraining value first: fewest undecided peers holding it
        d = dom[best]
        scored = []
        dd = d
        while dd:
            bit = dd & -dd
            dd ^= bit
            score = 0
            for p in peers[best]:
                if dom[p] & bit and dom[p] != bit:
                    score += 1
            scored.append((score, bit))
        scored.sort()
        for _, bit in scored:
            child = dom[:]
            child[best] = bit
            got = search(child, [best])
            if got is not None:
                return got
        return None

    # Seed propagation with givens and every inequality cell: processing a
    # full domain still trims neighbours (above 1 / below n), and the
    # cascade carries chain bounds through empty cells.
    dom = search(dom0, [i for i in range(m) if touched[i] or givens[i]])
    return [d.bit_length() for d in dom]


def main():
    in_dir = os.environ.get("MAKEFUN_INPUT_DIR") or "/input"
    out_dir = os.environ.get("MAKEFUN_OUTPUT_DIR") or "/output"
    name = [f for f in os.listdir(in_dir) if f.endswith(".in")][0]
    with open(os.path.join(in_dir, name), "rb") as f:
        nums = list(map(int, f.read().split()))
    pos = 1
    out_lines = []
    for _ in range(nums[0]):
        n, k = nums[pos], nums[pos + 1]
        pos += 2
        givens = nums[pos:pos + n * n]
        pos += n * n
        ineq = []
        for _ in range(k):
            r1, c1, r2, c2 = nums[pos:pos + 4]
            pos += 4
            ineq.append((r1 * n + c1, r2 * n + c2))
        vals = solve(n, givens, ineq)
        for r in range(n):
            out_lines.append(" ".join(map(str, vals[r * n:(r + 1) * n])))
    os.makedirs(out_dir, exist_ok=True)
    with open(os.path.join(out_dir, name[:-3] + ".out"), "w") as f:
        f.write("\n".join(out_lines) + "\n")


main()
