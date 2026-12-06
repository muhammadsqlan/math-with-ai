"""Direct checker for spanning trees in the cyclic minimum proper coloring."""
import argparse
import itertools
import math
import random


def partition(m):
    n=3*m
    return [[3*i,(3*i+1)%n,(3*i+5)%n] for i in range(m)]


def bad_colors(blocks):
    n=sum(map(len,blocks))
    loc=[None]*n
    for i,block in enumerate(blocks):
        for x in block:
            assert 0<=x<n and loc[x] is None
            loc[x]=i
    assert None not in loc
    bad=[]
    for u in range(n):
        reached={0}
        todo=[0]
        while todo:
            i=todo.pop()
            for x in blocks[i]:
                j=loc[(2*u-x)%n]
                if j not in reached:
                    reached.add(j)
                    todo.append(j)
        if len(reached)!=len(blocks): bad.append(u)
    return bad


def swap(blocks,i,j,r):
    blocks[i][r],blocks[j][r]=blocks[j][r],blocks[i][r]


def randcert(n):
    rng=random.Random(909000+n)
    a=list(range(n))
    sizes=[3]*(n//3)
    sizes[-1]+=n%3
    for trial in range(1,100001):
        rng.shuffle(a)
        ptr=0
        blocks=[]
        for size in sizes:
            blocks.append(a[ptr:ptr+size])
            ptr+=size
        if not bad_colors(blocks): return trial,blocks
    raise AssertionError(n)


if __name__=='__main__':
    for m in range(1,52,2):
        blocks=partition(m)
        print(m,'initial bad',len(bad_colors(blocks)),end='; ')
        if m%3==0:
            works=[]
            for j in range(1,min(m,20)):
                for r in range(3):
                    swap(blocks,0,j,r)
                    if not bad_colors(blocks): works.append((j,r))
                    swap(blocks,0,j,r)
            print('one swap',works[:10])
        else: print()
