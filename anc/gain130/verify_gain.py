"""Exact numerical checks for the modified proof. Run with Python and NumPy."""
from math import comb
from root_gain import frontier
from sweep_search import cube, option

plan = [(38,8),(44,7),(50,7),(57,6),(64,6),(72,5),(82,5),(94,4)]


def check_cube(D):
    m = D-91
    f = cube(D)
    t,s = f.numerator,f.denominator-f.numerator
    B = 2**m
    x,y = 1,sum(comb(m,k) for k in range(9))
    for i in range(1,m+1):
        c,d = comb(m,i),comb(m,i+8)
        if (s+t)*(B-y)<=s*(B-x) and (s+t)*(B-y-d)<=s*(B-x-c):
            z = B
        else:
            assert d>0
            z = max(x,min(x+c,(2*s*max(0,c*y-d*x)+t*d)//(2*t*d)))
        assert z>0
        for u,v in [(x,y),(x+c,y+d)]:
            assert (s*u+t*z)**(s+t)*B**t<=((s+t)*v)**(s+t)*z**t,(D,i,s,t)
        x,y = x+c,y+d
    assert x==y==B
    return s,t


def schedule():
    n,C,x = 4802,313304,26083328
    gains = {}
    for b,p in plan:
        n += 13*b
        T,ds = option(n,b,p)
        assert p+2<=b and n<=12000
        C += T
        for i in reversed(range(p+1)):
            D = ds[i]
            if D not in gains:
                gains[D] = check_cube(D)
            s,t = gains[D]
            m = b-i-1-(i<p)
            assert 183<=D<=648 and 1<=m<100 and min(s,t)>0
            assert 317*(n-13*(i+(i<p))-1)<=200*(m*D+238)
            assert 278*i+123*(i<p)+63+D*(m+1)<=T
            a,h = (D-91)*t,D*(s+t)
            if i==p:
                rhs = 50*a*(x-155*65536)-h*65536
                lhs = 50*(h-a)
            else:
                rhs = 143*50*a*x+50*1790*a*v-143*h*65536
                lhs = 50*(143*(h-a)+1790*a)
            v = rhs//lhs
            assert v>0 and lhs*v<=rhs
        x += v
        print(n,b,p,T,C,x)
    assert (n,C,x)==(11315,426760,116120845)
    return C,x


def finish(C,x):
    # Lower bound for X^gamma via 3^11315, using a small rational log bound.
    assert 3**1000000 > 2**1584962
    assert 11315*1127*1584962*1000 >= 1250*1000000*(16169*1000+154)
    assert 1112**1000 <= 2**154*1000**1000
    assert 20**1127*10**1250 <= 149**1250
    assert 134217727*100 <= 2821*4758227
    # At least 21.5 units of leaves, at most 21.25 units discarded.
    assert 254*1112*8192*2 >= 256*2821*149*43
    d = 256
    k = (x*d)//65536
    assert (4*3**11314)**d <= 85**d*2**(16156*d+k)
    P = C+3804+266-16154
    assert C>=410000 and 12*(399922+C+3804)+320<=25*P
    assert P==414676
    print('P =',P,'gain =',414806-P)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    C,x = schedule()
    assert frontier(3**16)==4758227
    finish(C,x)
