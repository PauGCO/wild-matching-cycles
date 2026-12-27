"""Independent bounded model check, never used to prove the general formula.

A bit position represents a colouring. Each cycle is enumerated once by its
least starting vertex and one of the two orientations. No graph library,
proof code or finite-base certificates are imported.
"""
from itertools import combinations, permutations
from math import comb

def answer(s,t):
    k=(s+2)//3
    return 5 if s==t==3 else 4*k if s==t and s%3==0 else t+k-1

def boards(n):
    edges=list(combinations(range(n),2))
    matching={(a,a+1) for a in range(0,n-1,2)}
    count=1<<(len(edges)-len(matching))
    all_bits=(1<<count)-1
    red={}
    blue={}
    m=0
    for a,b in edges:
        if (a,b) in matching:
            r=u=all_bits
        else:
            width=1<<m
            r=((1<<width)-1)<<width
            stride=2*width
            while stride<count:
                r |= r<<stride
                stride*=2
            u=r^all_bits
            m+=1
        red[a,b]=red[b,a]=r
        blue[a,b]=blue[b,a]=u
    rc,bc={},{}
    for k in range(3,9):
        hasr=hasb=0
        for vertices in combinations(range(n),k):
            for tail in permutations(vertices[1:]):
                if tail[0]>tail[-1]:
                    continue
                tour=(vertices[0],)+tail+(vertices[0],)
                r=b=all_bits
                for x,y in zip(tour,tour[1:]):
                    if red[x,y] is not all_bits:
                        r &= red[x,y]
                        b &= blue[x,y]
                hasr |= r
                hasb |= b
        if hasr.bit_count()!=hasb.bit_count():
            raise ValueError('Colour exchange failed')
        rc[k]=hasr
        bc[k]=hasb
    return count,all_bits,rc,bc

def main():
    total=0
    checked=0
    first={}
    for n in range(9):
        count,all_bits,r,b=boards(n)
        if count!=2**(comb(n,2)-n//2):
            raise ValueError(n)
        total+=count
        print(f'n={n}   labelled colourings for a fixed maximum matching = {count}')
        for s in range(3,9):
            for t in range(s,9):
                bad=all_bits^(r[s]|b[t])
                if (bad==0)!=(answer(s,t)<=n):
                    raise ValueError((n,s,t))
                if not bad:
                    first.setdefault((s,t),n)
                checked+=1
    print('Exact values whose predicted forcing order is at most 8')
    for pair,n in sorted(first.items()):
        print(pair,n)
    print(f'{total} colourings and {checked} parameter triples checked. All agree.')
if __name__=='__main__':
    main()
