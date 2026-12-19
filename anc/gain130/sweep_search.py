from math import comb, log2
from functools import lru_cache
from itertools import accumulate
from fractions import Fraction


@lru_cache(None)
def cube(D):
    m = D - 91
    ball = list(accumulate([comb(m,i) for i in range(m+1)] + [0]*9))
    # Minimize gain along each binomial chord, including interior points.
    g = 1
    for i in range(m-8):
        x,y = ball[i],ball[i+8]
        c,d = comb(m,i+1),comb(m,i+9)
        if y >= 2**(m-1):
            break
        def ratio(z):
            return 1-(m-log2(y+d/c*(z-x)))/(m-log2(z))
        g = min(g,ratio(x))
        for _ in range(5):
            z = (1-g)*(c*y-d*x)/(g*d)
            if not x < z < x+c:
                break
            g = min(g,ratio(z))
    return max(Fraction(int((g-1e-10)*j),j) for j in range(2,501))


@lru_cache(None)
def option(n,b,p):
    ds = []
    T = 0
    for i in range(p+1):
        j = i + (i<p)
        m = b-j-1
        D = max(183, (317*(n-13*j-1)-47600+200*m-1)//(200*m))
        T = max(T,278*i+123*(i<p)+63+D*(m+1))
        ds.append(D)
    return T,ds


@lru_cache(None)
def coeff(D):
    f = cube(D)
    a = (D-91)*f.numerator
    h = D*f.denominator
    return a,h


def step(x,ds):
    a,h = coeff(ds[-1])
    v = (50*a*(x-155*65536)-h*65536)//(50*(h-a))
    for D in ds[-2::-1]:
        a,h = coeff(D)
        v = (143*50*a*x+50*1790*a*v-143*h*65536)//(50*(143*(h-a)+1790*a))
    return x+v


base = [(41,8),(43,7),(50,7),(56,6),(64,6),(71,5),(82,5),(94,4)]


def run(plan,verbose=False):
    n,C,x = 4802,313304,26083328
    for b,p in plan:
        n += 13*b
        T,ds = option(n,b,p)
        C += T
        x = step(x,ds)
        if verbose:
            print(n,b,p,T,ds,x)
    return C,(x-116207616)/65536


def search(width=8):
    states = {0:[(313304,26083328,[])]}
    center = 0
    for k,(b0,p0) in enumerate(base):
        center += b0
        new = {}
        for z in ([501] if k==7 else range(center-width,center+width+1)):
            candidates = []
            for prev,rows in states.items():
                b = z-prev
                if abs(b-b0)>width or b>100:
                    continue
                for p in range(p0-3,p0+4):
                    T,ds = option(4802+13*z,b,p)
                    if ds[-1]>340:
                        continue
                    for C,x,path in rows:
                        candidates.append((C+T,step(x,ds),path+[(b,p)]))
            best = 0
            new[z] = []
            for C,x,path in sorted(candidates):
                if x>best:
                    best = x
                    new[z].append((C,x,path))
            # Keep points close to the upper envelope.
            rows = new[z]
            if not rows:
                continue
            scale = 116207616/rows[len(rows)//2][1]
            scores = [C-x*scale*112/65536 for C,x,_ in rows]
            low = min(scores)
            new[z] = [r for r,s in zip(rows,scores) if s<=low+180 or k==7]
        states = new
        print(k,sum(map(len,states.values())),flush=True)
    return states[501]


if __name__ == '__main__':
    for C,x,path in search():
        if 1771.8 < x/65536 < 1772.6:
            print(C,x,x/65536,path)
