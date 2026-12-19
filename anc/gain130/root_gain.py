from pathlib import Path
import re
from functools import lru_cache

folder = Path(__file__).resolve().parents[2]/'lean/collatz-density-local/Level/Count/Data'


def check_dispatch(text):
    """Evaluate the Lean fieldTable / bits / row decision trees on every used index."""
    definitions = dict(re.findall(
        r'def (fieldTable|bits[A-I]|row[A-I]\d+) \(i : Nat\) : Nat :=\s*([^\n]+)',text))
    def parse(tokens):
        name = next(tokens)
        if name != 'if':
            return name
        threshold = int(next(tokens))
        return threshold,parse(tokens),parse(tokens)
    trees = {name:parse(iter(re.findall(r'if|\d+|field\d+|row[A-I]\d+|bits[A-I]',body)))
             for name,body in definitions.items()}
    for i in range(6561):
        if i%3==1:
            continue
        node = 'fieldTable'
        while node in trees:
            node = trees[node]
            while isinstance(node,tuple):
                node = node[1] if i<node[0] else node[2]
        assert node==f'field{i}'


@lru_cache(None)
def table():
    fields = {}
    dispatch = []
    for file in sorted(folder.glob('TreeNewData*.lean')):
        with file.open(encoding='utf8') as stream:
            dispatch.extend(line for line in stream if 'def ' in line or 'if i <' in line)
    check_dispatch(''.join(dispatch))
    for file in sorted(folder.glob('TreeNewData?.lean')):
        for j,body in re.findall(r'def field(\d+) : Nat := parse.((?:\s+0x[0-9a-fA-F]+){16})',file.read_text(encoding='utf8')):
            assert all(len(w)==1643 for w in body.split())
            fields[int(j)] = int(''.join(w[2:] for w in body.split()),16)
    assert set(fields)=={i for i in range(6561) if i%3!=1}
    return fields


def u(i):
    if i%3==1:
        return 76917044*u(4*i+2)//2**28
    j,k = i%6561,i//6561%6561
    v = table()[j] >> (16*(4*(k%1641)+k//1641)) & 65535
    return (8192+v%8192) << (6+v//8192)


def frontier(n):
    import numpy as np
    data = np.zeros((6561,6564),dtype=np.uint16)
    for j,z in table().items():
        data[j] = np.frombuffer(z.to_bytes(13128,'little'),dtype='<u2').reshape(-1,4).T.ravel()
    def unpack(i):
        x = data[i%6561,i//6561%6561].astype(np.int64)
        return (8192+x%8192) << (6+x//8192)
    def base(i):
        j = i%3==1
        w = unpack(i)
        w[j] = 76917044*unpack(4*i[j]+2)//2**28
        return w
    def visit(i):
        ids = np.flatnonzero(i<n)
        j = i[ids]
        r = j%3
        h = j//3
        side = np.where(r==0,4*h,2*h+1)
        has = r!=1
        children = np.concatenate((4*j+2,side[has]))
        return ids,j,r,has,children
    test = np.array([1,6,6561,3**16-1,3**16,4*3**16-2])
    assert base(test).tolist()==[u(int(i)) for i in test]
    levels = []
    i = np.array([1],dtype=np.int64)
    while np.any(i<n):
        levels.append(i)
        i = visit(i)[-1]
    weights = base(i)
    print(n,len(levels),sum(map(len,levels))+len(i))
    for i in reversed(levels):
        w = base(i)
        ids,j,r,has,_ = visit(i)
        # Bound all signed int64 products before evaluation.
        assert 1<=j.min() and 0<=weights.min() and weights.max()<=2**28
        a = 76917044*weights[:len(j)]
        b = np.where(r[has]==0,207107160,386904479)*weights[len(j):]
        x = 3*j[has]+2
        # Split the quotient to avoid overflowing the intermediate product.
        q = b//(2*x)
        b += (q//1250)*1127+(q%1250)*1127//1250
        a[has] = np.minimum(220*a[has],a[has]+b)
        w[ids] = np.maximum(w[ids],a//2**28)
        weights = w
    return int(weights[0])


if __name__=='__main__':
    print(frontier(3**16))
