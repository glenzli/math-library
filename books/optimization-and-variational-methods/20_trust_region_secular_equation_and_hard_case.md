# 第二十章　乘子降到谱的端点时，还差多少半径

上一章的全局证书只剩两个对象待找：一个乘子和解出来的步子。如果移位矩阵正定，那么对每个乘子只需解一次线性方程，步长随乘子增加而缩短，可以做一维求根。但有一种情况恰好停在谱端点：矩阵变成奇异了，计算出的最短解却还没有达到球面。那里缺的不是更精确的求根，而是线性方程的零空间提供的另一段长度。

## 20.1 带正间隔的一维求根

设 $h_1\le\cdots\le h_n$ 是 $H$ 的特征值，选相应正交特征基 $u_i$，令 $g_i=u_i^{\mathsf T}g$。将允许的乘子下端记为 $\ell=\max(0,-h_1)$。对 $\lambda>\ell$，
$$
x(\lambda)=-\sum_i\frac{g_i}{h_i+\lambda}u_i,\qquad
\phi(\lambda)=\|x(\lambda)\|=\left(\sum_i\frac{g_i^2}{(h_i+\lambda)^2}\right)^{1/2}.
\tag{20.1}
$$
这是由平移后的线性方程解出，再用互补条件寻找 $\phi(\lambda)=\Delta$。它也称久期方程。

**命题 20.1（常规根与区间上端）。** 若 $g\ne0$，$\phi$ 在 $(\ell,\infty)$ 连续严格递减并趋零。若左极限 $L=\phi(\ell+)$ 大于 $\Delta$（可为无限），恰有一个根 $\lambda_*>\ell$。取
$$
\lambda_{\rm hi}=\ell+\frac{\|g\|}{\Delta}
\tag{20.2}
$$
是一个合法的区间上端；若在它处没有已经取等，可在左侧选择一个 $\phi(\lambda)>\Delta$ 的点，再做二分求根。

**证明。** 式（20.1）中的分母均正，至少一个分子非零。对平方逐项微分便严格为负，且全部项趋零。左极限大于 $\Delta$ 时，介值定理给根，严格递减给唯一性。因为 $h_i+\lambda\ge h_1+\lambda\ge\lambda-\ell$，式（20.1）给 $\phi(\lambda)\le\|g\|/(\lambda-\ell)$，代入式（20.2）即得 $\phi(\lambda_{\rm hi})\le\Delta$。若左端奇异，二分所需的是有括住根的左右值，不要求直接在奇异端点逆矩阵。所得到的根给正定移位且 $\|x\|=\Delta$，由上章证书得全局解唯一。

## 20.2 到端点不是算法失败，而是出现另一份解

**定理 20.2（端点解与硬情形）。** 若 $L\le\Delta$，则 $g\in\operatorname{im}(H+\ell I)$。置
$$
x_0=-(H+\ell I)^\dagger g,\qquad W=\ker(H+\ell I).
$$
有 $x_0\perp W$、$\|x_0\|=L$。若 $\ell=0$，全部全局解为
$$
x=x_0+z,\quad z\in W,\quad \|z\|^2\le\Delta^2-\|x_0\|^2.
\tag{20.3}
$$
若 $\ell>0$，则 $W$ 是 $H$ 的最低特征空间，全部全局解为
$$
x=x_0+z,\quad z\in W,\quad \|z\|^2=\Delta^2-\|x_0\|^2.
\tag{20.4}
$$
后一种情形通常称硬情形；若不等半径有严格余量，则必须在最低特征空间补一个非零分量。

**证明。** 若 $g_i\ne0$ 且 $h_i+\ell=0$，式（20.1）对应项的分母趋零，将有 $L=\infty$。故当 $L$ 有限时，$g$ 与核正交，对称性给它在像中；用剩下的谱坐标取左极限即得 $\|x_0\|=L$。方程 $(H+\ell I)x=-g$ 的全部解是 $x_0+W$，且 $x_0\perp W$。若 $\ell=0$，证书只需可行性，平方范数由两部分相加给式（20.3）。若 $\ell>0$，矩阵在最低特征空间上为零，故 $W$ 非平凡，可选一向量补到规定长度；互补条件要求正好在球面，给式（20.4）。这些解均满足证书，而上一章的等号刻画说明已包括全部全局解。若 $g=0$，式（20.1）恒为零，本定理照样适用，并不需要假设存在严格递减的根。

当 $L=\Delta$ 时，补量为零，即使端点矩阵奇异也仍然只有一个解；当 $\ell>0,L<\Delta$ 时，最优集合在某个平移的最低特征空间内成一个球面。检测到底哪种情形发生，要看 $g$ 的核投影与最短解的长度，而不能只看是否逆矩阵报错。

## 20.3 半径变化时，乘子读出边际价值

令 $v(\Delta)$ 为半径 $\Delta$ 下的全局最小值。在常规根分支假设 $\lambda(\Delta)>\ell$。令 $x=x(\lambda(\Delta))$。

**命题 20.3（常规分支及端点分支的值导数）。** 在常规根分支，
$$
\lambda'(\Delta)=-\frac{\Delta}{\sum_i g_i^2/(h_i+\lambda)^3},
\qquad v'(\Delta)=-\lambda(\Delta)\Delta .
\tag{20.5}
$$
端点分支上有 $v(\Delta)=-\tfrac12g^{\mathsf T}(H+\ell I)^\dagger g-\ell\Delta^2/2$，所以在其内部 $v'(\Delta)=-\ell\Delta$。

**证明。** 常规根满足平方方程 $\sum_i g_i^2/(h_i+\lambda)^2=\Delta^2$；左边的导数严格为负，故可局部求反函数，微分给第一式。由 $\|x\|^2=\Delta^2$ 得 $x^{\mathsf T}dx/d\Delta=\Delta$；又 $g+Hx=-\lambda x$，故对 $q(x)$ 微分得 $v'=-\lambda\Delta$。端点值由命题 19.3 在 $\lambda=\ell$ 时取等，代入并微分即得。在硬情形中，最小点可以不唯一，但这个值的边际变化仍由同一个乘子决定。

## 习题

[本章习题解答](SOLUTIONS.md#第二十章)

<div data-mb-exercise="ch20-ex01">

**练习 20.1。** 取 $H=\operatorname{diag}(-2,3)$、$g=(0,-1)^{\mathsf T}$。分别在 $\Delta=1/10,\ 1/5,\ 1/2$ 时求最优乘子和全部全局解，比较根在内部、根恰碰端点、端点需补方向三种情况。

</div>

<div data-mb-exercise="ch20-ex02">

**练习 20.2。** 设 $H=\operatorname{diag}(-1,-1,3)$、$g=(0,0,-2)^{\mathsf T}$、$\Delta=1$。求最优集合与最优值，描述它为何不是只有正负两个点。

</div>

<div data-mb-exercise="ch20-ex03">

**练习 20.3。** 设 $H=\operatorname{diag}(-1,2)$、$g=(\gamma,-3/2)^{\mathsf T}$、$\Delta=1$。对 $\gamma\ne0$ 证明解唯一，并求 $\gamma$ 从正、负两侧趋零时的解极限及 $\lambda_\gamma-1$ 的首项。

</div>

<div data-mb-exercise="ch20-ex04">

**练习 20.4。** 一维取 $H=3,g=-6$。写出全部 $\Delta>0$ 上的最优值函数与乘子，直接核对公式（20.5）以及从受限转入不受限时一阶导数是否接上。

</div>

<div data-mb-exercise="ch20-ex05">

**练习 20.5。** 设 $H=\operatorname{diag}(-4,2)$、$\Delta=1/3$。若 $g=(1,0)^{\mathsf T}$，求常规根并核对式（20.2）的区间上端。若改成长度相同的 $g=(0,1)^{\mathsf T}$，说明为何不能仅凭同一个区间就继续寻找常规根，并给出正确最优解。

</div>
