"""Exact reproduction of the reviewed nine-player witness. No optimizer or simulation."""
from fractions import Fraction as F
from itertools import product
import json
def proof():
    wins={True:0,False:0}
    weights=[(7,13)]*3+[(2197,2254),(1,1),(1,1)]
    for a,b,c,u,v,w in product((False,True),repeat=6):
        outputs=[a and c,a and b,b and c,u,u,v,v,w,w]
        weight=1
        for pair,bit in zip(weights,(a,b,c,u,v,w)): weight*=pair[bit]
        for side in wins:
            if all(x==side for x in outputs): wins[side]+=weight
    total=20**3*4451*4
    A,B=F(13**3,8000),F(7**3+3*13*7**2,8000)
    p=F(2254,4451); achieved=F(2476019,71216000)
    assert wins[True]==wins[False]==4952038
    assert F(wins[True],total)==A*p/4==B*(1-p)/4==achieved
    old_trial=F(156,239)**3/8; separator=F(34761,1000000)
    assert 156**3-(83**3+3*156*83**2)==577
    assert old_trial < separator < achieved
    return {"each_favorable_weight":wins[True],"total_weight":total,"each_probability":str(achieved),"trial_upper":str(old_trial),"separator":str(separator),"threshold_patterns":64}
if __name__=="__main__": print(json.dumps(proof(),indent=2))
