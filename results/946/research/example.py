"""One elementary certificate for the film's 3 by 6 board. Coordinates are zero based."""
from itertools import pairwise

BOARD = ((1,4,6,3,3,2), (5,5,1,5,1,1), (6,4,4,2,3,5))
MOVES = "EEESENESSWWWNWSWNN"
# Up, down, north (far side), south (front), west, east.
START = (1,6,5,2,4,3)
STEP = {"E":(1,0), "W":(-1,0), "S":(0,1), "N":(0,-1)}
PERM = {"E":(4,5,2,3,1,0), "W":(5,4,2,3,0,1),
        "S":(2,3,1,0,4,5), "N":(3,2,0,1,4,5)}

def edge(p,q):
    return tuple(sorted((p,q)))

def replay():
    pos=(0,0)
    frame=START
    path=[pos]
    frames=[frame]
    for move in MOVES:
        dx,dy=STEP[move]
        pos=(pos[0]+dx,pos[1]+dy)
        frame=tuple(frame[i] for i in PERM[move])
        path.append(pos)
        frames.append(frame)
    return path,frames

def from_outer(top,bottom):
    width=len(top)
    h=[[a!=b for a,b in pairwise(row)] for row in (top,bottom)]
    mid=[2-int(u)-int(v) for u,v in zip(*h)]
    assert all(x in (0,1) for x in mid)
    edges=set()
    for y,bits in enumerate((h[0],mid,h[1])):
        edges.update(edge((x,y),(x+1,y)) for x,b in enumerate(bits) if b)
    for y,row in zip((0,2),h):
        padded=[False,*row,False]
        for x in range(width):
            needed=2-int(padded[x])-int(padded[x+1])
            assert needed in (0,1)
            if needed:
                edges.add(edge((x,y),(x,1)))
    return edges

PATH,FRAMES=replay()
EDGES={edge(p,q) for p,q in pairwise(PATH)}
assert len(MOVES)==len(EDGES)==18
assert PATH[-1]==PATH[0] and FRAMES[-1]==START
assert set(PATH[:-1])=={(x,y) for x in range(6) for y in range(3)}
assert all(BOARD[y][x]==f[0] for (x,y),f in zip(PATH,FRAMES))
assert from_outer(BOARD[0],BOARD[2])==EDGES
if __name__=="__main__":
    print("18 different squares, all top numbers, all six final face directions, and all 18 reconstructed edges checked.")
