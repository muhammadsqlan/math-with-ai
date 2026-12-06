Write $D=\operatorname{diag}(1,i,-1,-i)$, $A=2D$, $B=-(1+i)D$. Both are diagonal and normal. The determinantal range is $\Delta=\{\det(A+UBU^*):U\text{ unitary}\}$.

Number the entries of $B$ in their original order, $(-1-i,1-i,1+i,-1+i)$. For an order $\pi$, a permutation matrix gives the point $d_\pi=\prod_{j=1}^4(a_j+b_{\pi(j)})$. These are the four products in the film.

| Order | Four factors | Product |
|---|---|---|
| 1234 | $(1-i)(1+i)(-1+i)(-1-i)$ | $4$ |
| 1243 | $(1-i)(1+i)(-3+i)(1-i)$ | $-4+8i$ |
| 1423 | $(1-i)(-1+3i)(-1-i)(1-i)$ | $-4-8i$ |
| 4123 | $(1+i)(-1+i)(-1-i)(1-i)$ | $4$ |

Successive orders interchange positions 3 and 4, then 2 and 3, then 1 and 2. For any one swap, write $x,y$ for the selected entries of $A$ and $u,v$ for the paired entries of $B$. Conjugate the selected block of $B$ by $R=\left(\begin{smallmatrix}c&-s\\s&c\end{smallmatrix}\right)$ with $c=\cos\theta,\ s=\sin\theta$. The diagonal entries of $R\operatorname{diag}(u,v)R^*$ are $c^2u+s^2v$ and $s^2u+c^2v$. Its determinant is $uv$. Adding $\operatorname{diag}(x,y)$ gives determinant


$$
xy+uv+x(s^2u+c^2v)+y(c^2u+s^2v)
=c^2(x+u)(y+v)+s^2(x+v)(y+u).
$$


The two untouched factors multiply both terms. Hence the full determinant is $c^2d_{\rm old}+s^2d_{\rm new}$; $\sin^2\theta$ ranges from 0 to 1 over a quarter turn. For the first swap the halfway value is $\tfrac12[4+(-4+8i)]=4i$.

The three segments make a closed triangle in the determinant plane. The first and last orders differ, but their determinants agree. Its vertices are noncollinear and $0=\frac12(4)+\frac14(-4+8i)+\frac14(-4-8i)$. Strict positivity of these weights places zero in its interior.

For every unit vector $v$, the outputs $Av$ and $UBU^*v$ have lengths 2 and $\sqrt2$, respectively. By the reverse triangle inequality, $\|(A+UBU^*)v\|\ge 2-\sqrt2>0$. Each sum has trivial kernel, so its determinant is nonzero. This argument covers all complex unitaries.

The oriented triangle has winding number $+1$ about zero. Every constant loop in the punctured plane has winding number 0. Winding number is invariant under continuous deformations that avoid zero, so this loop cannot contract in $\Delta$. The conclusion concerns the triangle boundary and omission of zero. The broader Marcus–de Oliveira conjecture asks whether $\Delta$ lies in the convex hull of *all* the permutation products. An interior point of such a hull may be missing from $\Delta$.
