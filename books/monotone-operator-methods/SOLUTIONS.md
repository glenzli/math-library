# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 的解答。** 按定义 1.3，这个映射是 $T_\eta\circ T_\eta$。由命题 1.5，第一次前向更新把任意点对的距离乘以 $\rho_{\mathrm{f}}(\eta)$，第二次再乘同一因子。因此精确的距离因子是
$$
\rho_{\mathrm{f}}(\eta)^2=1+\eta^2.
$$
在 $\eta>0$ 时因子大于 $1$，所以不收缩；$\eta=0$ 时得到恒等映射，也不收缩。

由命题 1.2 的 $J^2=-I$，
$$
T_\eta(T_\eta(x))=(I-\eta J)^2x=(1-\eta^2)x-2\eta Jx.
$$
真正的外梯度更新是 $(1-\eta^2)x-\eta Jx$，见命题 1.5 的证明。两次前向比它多了切向项 $-\eta Jx$。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 的解答。** 对任意 $x,z\in\mathbb R^2$，令 $v=x-z$。命题 1.2 给出
$$
\langle F_\omega(x)-F_\omega(z),v\rangle
=\omega\langle Jv,v\rangle=0,\qquad
\|F_\omega(x)-F_\omega(z)\|=|\omega|\|v\|.
$$
按定义 1.1，它是单调的；取 $v\ne 0$ 可知最小 Lipschitz 常数为 $|\omega|$，这也包括 $\omega=0$ 的情形。

试探点是 $y=x-\eta\omega Jx$。利用 $J^2=-I$，有 $F_\omega(y)=\omega Jx+\eta\omega^2x$。代回定义 1.3 得
$$
S_\eta(x)=(1-\eta^2\omega^2)x-\eta\omega Jx.
$$
用命题 1.5 证明中的模长平方公式，得到距离因子的平方为 $(1-\eta^2\omega^2)^2+(\eta\omega)^2$。它与 $1$ 的差为
$$
(\eta\omega)^2\bigl((\eta\omega)^2-1\bigr).
$$
若 $\omega=0$，更新是恒等映射，没有收缩步长。若 $\omega\ne 0$，上式严格为负当且仅当 $0<|\eta\omega|<1$。由于 $\eta\ge 0$，精确范围为 $0<\eta<1/|\omega|$。旋转的方向随 $\omega$ 的符号改变，但距离因子只取决于它的绝对值。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 的解答。** 因子非负，最小化它等价于最小化它的平方。由命题 1.5，
$$
\rho_{\mathrm{e}}(\eta)^2
=1-\eta^2+\eta^4
=\left(\eta^2-\tfrac12\right)^2+\tfrac34.
$$
在 $\eta\ge 0$ 中，平方项只在 $\eta=1/\sqrt{2}$ 时为零。因此唯一的最优步长是 $1/\sqrt{2}$，最小因子是 $\sqrt{3}/2$。

原点不动，所以在命题 1.5 的距离公式中取 $z=0$，并逐轮相乘。初始模长为 $1$ 时，第 $k$ 次更新后的模长为 $(\sqrt{3}/2)^k$，它随 $k$ 严格递减。第 $4$ 次后的模长为 $9/16>1/2$；第 $5$ 次后为 $9\sqrt{3}/32<1/2$，因为 $243<256$，即 $(9\sqrt{3})^2<16^2$。所以第一次达到要求的是第 $5$ 次更新。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 的解答。** 由命题 1.2 的 $J^2=-I$，有 $Jy=Jx+ax$，于是
$$
U_{a,b}(x)=(1-ab)x-bJx.
$$
这个映射是线性的。对任意点对的差向量应用命题 1.5 证明中的模长平方公式，得到精确距离因子的平方为 $(1-ab)^2+b^2$。按定义 1.4，收缩等价于这个平方严格小于 $1$，即
$$
b\bigl((1+a^2)b-2a\bigr)<0.
$$
若 $b=0$，更新为恒等映射，不收缩。若 $b>0$，不等式等价于 $b<2a/(1+a^2)$，这也要求 $a>0$。所以全部收缩参数对满足
$$
a>0,\qquad 0<b<\frac{2a}{1+a^2}.
$$
取 $a=b=\eta>0$，第二个不等式可除以 $\eta$，化为 $1+\eta^2<2$，即 $\eta<1$。加上正步长的要求，得到 $0<\eta<1$，与命题 1.5 一致。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 的解答。** 任取 $x=(s,t)$ 和 $z=(u,v)$。因为 $\arctan$ 在实轴上可微，且其导数为 $1/(1+s^2)$，一元中值定理给出
$$
\arctan s-\arctan u=c(s-u),\qquad 0<c\le 1.
$$
若 $s=u$，可直接取 $c=1$。因此
$$
\begin{aligned}
\langle H(x)-H(z),x-z\rangle&=c(s-u)^2+(t-v)^2\ge 0,\\
\|H(x)-H(z)\|^2&=c^2(s-u)^2+(t-v)^2\le\|x-z\|^2.
\end{aligned}
$$
由定义 1.1，$H$ 单调且 $1$-Lipschitz。取 $s=u$、$t\ne v$，最后一个不等式取等号，故 $1$ 是最小常数。由于 $\arctan$ 严格递增且 $\arctan 0=0$，$H(s,t)=0$ 要求 $s=t=0$。

固定任意 $\eta\ge 0$。原点是零点，故按定义 1.3 有 $S_\eta(0)=0$。对横轴上的 $x=(s,0)$，试探点是 $(s-\eta\arctan s,0)$，因此
$$
S_\eta(s,0)=\bigl(s-\eta\arctan(s-\eta\arctan s),0\bigr).
$$
因为 $\arctan$ 的绝对值不超过 $\pi/2$，这次更新的位移模长不超过 $\eta\pi/2$。对 $s>0$，由三角不等式，
$$
\|S_\eta(s,0)-S_\eta(0)\|\ge s-\eta\pi/2.
$$
若 $S_\eta$ 是收缩映射，就存在 $q<1$，使得左边对所有 $s>0$ 都不超过 $qs$。这将要求 $(1-q)s\le\eta\pi/2$ 对所有 $s>0$ 成立；取 $s>\eta\pi/(2(1-q))$ 即得矛盾。因此即使零点唯一，也没有一个小于 $1$ 的因子可以控制所有点对。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解答。** 对任意 $(u,v),(u',v')\in\mathbb R^2$，位置差与箭头差的内积为
$$
\langle (u-u',v-v'),(3(u-u'),0)\rangle=3(u-u')^2\ge 0.
$$
所以 $A$ 按定义 2.2 是单调的。给定输入 $(s,t)\in\mathbb R^2$，新点 $(u,v)$ 必须满足
$$
(s,t)=((1+3\lambda)u,v).
$$
因为 $1+3\lambda>0$，每个输入都有唯一解。按定义 2.4，更新的定义域是 $\mathbb R^2$，公式为
$$
J_{\lambda A}(s,t)=\left(\frac{s}{1+3\lambda},t\right).
$$
由命题 2.11，不动点正是零点，即第一坐标为 $0$ 的全部点。特别地，$(0,0)$ 和 $(0,1)$ 都不动，它们更新前后的距离都是 $1$，所以不存在题设的 $q<1$。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解答。** 比较两点 $y<z$ 时，只有两点处都能取到箭头才需要检验单调性。若 $0<y<z$，两支箭头都为零。若 $y=0<z$，则任意 $a\in N(y)$ 都有 $a\le 0=b$，其中 $b\in N(z)$。这两种情形均有 $(y-z)(a-b)\ge0$。若 $y>z$，交换两点即可；若 $y=z$，乘积为零。由定义 2.2，$N$ 单调。

若新点 $y>0$，则唯一可用箭头是 $0$，所以 $x=y>0$。若 $y=0$，则 $x=\lambda a$，其中 $a\le 0$；这恰好覆盖全部 $x\le 0$。负的新点没有箭头，不能满足更新方程。故定义域为 $\mathbb R$，且 $J_{\lambda N}x=\max\{x,0\}$，其中 $x=0$ 归到新点为零的情形。

记 $J=J_{\lambda N}$，则 $x-Jx=\min\{x,0\}$。按命题 2.9 证明中的平方展开，取等号当且仅当
$$
(Jx-Jx')\big((x-Jx)-(x'-Jx')\big)=0.
$$
若两输入都非负，第二个因子为零；若两输入都非正，第一个因子为零。这也涵盖至少一个输入为零的情形。若两输入一正一负，例如 $x>0>x'$，两个因子分别为 $x$ 和 $-x'$，乘积严格为正；交换输入不改变乘积。因此，取等号的充要条件是 $xx'\ge 0$。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解答。** 由例 2.5，初点 $0$ 更新后仍为 $0$，所以可以一直更新。一个非零点 $x$ 能更新一步，当且仅当 $|x|>\lambda$。此时新点与 $x$ 同号，绝对值是 $|x|-\lambda>0$。

对非零初点，用归纳法证明能更新至少 $m$ 步的充要条件是 $|x_0|>m\lambda$。一步的结论已经得到。假设结论对 $m$ 步成立。要能走 $m+1$ 步，首先要有 $|x_0|>\lambda$；得到的非零新点还要能走 $m$ 步，即 $|x_0|-\lambda>m\lambda$。这两个要求合起来恰好是 $|x_0|>(m+1)\lambda$，归纳完成。

因此，至少能走 $m$ 步的初点集为 $\{0\}\cup\{x\in\mathbb R:|x|>m\lambda\}$，边界 $|x|=m\lambda$ 不包括在内。任意非零初点的绝对值都不可能大于所有的 $m\lambda$，所以只有 $0$ 能一直更新。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解答。** 任取 $y,y'\in H$ 及 $a\in A(y)$、$a'\in A(y')$。按 $A$ 的定义，有 $x,x'\in D$ 使
$$
y=Tx,\qquad y'=Tx',\qquad
a=(x-y)/\lambda,\qquad a'=(x'-y')/\lambda.
$$
由 $T$ 的牢固非扩张性（定义 2.8），
$$
\lambda\langle y-y',a-a'\rangle
=\langle Tx-Tx',x-x'\rangle-\|Tx-Tx'\|^2\ge 0.
$$
因为 $\lambda>0$，所以 $A$ 满足定义 2.2 的单调性条件。

对每个 $x\in D$，取 $y=Tx$，就有 $(x-y)/\lambda\in A(y)$，故 $x\in\operatorname{ran}(I+\lambda A)$。反过来，若 $w\in\operatorname{ran}(I+\lambda A)$，则存在 $y\in H$ 和 $a\in A(y)$ 使 $w=y+\lambda a$。按 $A(y)$ 的定义，这个 $a$ 来自某个 $x\in D$，且 $a=(x-y)/\lambda$，所以 $w=x\in D$。因此值域恰好为 $D$。对每个 $x\in D$，前面已验证 $Tx$ 是隐式方程的解；用命题 2.3 的唯一性和定义 2.4，得到 $J_{\lambda A}x=Tx$。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解答。** 记 $J=J_{\lambda A}$。对 $0\le k<N$，$x_k$ 在 $J$ 的定义域内，且 $z$ 是零点，所以命题 2.11 给出
$$
\|x_k-x_{k+1}\|^2
\le \|x_k-z\|^2-\|x_{k+1}-z\|^2.
$$
将这些不等式相加，右边的中间项逐一抵消，得到第一个结论。

令 $r_k=\|x_k-x_{k+1}\|$。对 $1\le k<N$，$x_{k-1}$ 和 $x_k$ 都能更新。由命题 2.9 的非扩张性，
$$
r_k=\|Jx_{k-1}-Jx_k\|\le\|x_{k-1}-x_k\|=r_{k-1}.
$$
因此每个 $r_k$ 都不小于 $r_{N-1}$；当 $N=1$ 时不需要比较不同的项。于是
$$
N r_{N-1}^2\le\sum_{k=0}^{N-1}r_k^2\le\|x_0-z\|^2.
$$
最后，由定义 2.4，$x_N=Jx_{N-1}$ 意味着 $(x_{N-1}-x_N)/\lambda\in A(x_N)$。这支箭头的范数是 $r_{N-1}/\lambda$，开平方并除以正数 $\lambda$，便得到所求上界。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解。** 子问题只能在 $[0,3]$ 内取到有限值。在这个区间上配方：
$$
2u+\frac12(u-x)^2=\frac12(u-(x-2))^2+2x-2.
$$
如果 $x-2$ 在区间内，平方项可以取零；如果它在区间的一侧，靠它更近的那个端点使平方项最小。因此
$$
p=\min\{3,\max\{0,x-2\}\}.
$$
当 $x=4$ 时，$p=2$。式（3.2）的左端是 $f(2)-f(0)=4$，右端是 $(16-4-4)/2=4$，所以取等。当 $x=6$ 时，$p=3$，左端是 $6$，右端是 $(36-9-9)/2=9$，所以是严格不等式。两个旧点都不在有效域中，不能在三点式中取 $z=x$ 来使用式（3.3），也没有有限的旧目标值可供相减。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解。** 对任意 $p,z\in E$，平方展开给出
$$
f(z)-f(p)-\langle\beta p,z-p\rangle=\frac{\beta}{2}\|z-p\|^2.
$$
因此 $\beta p\in\partial f(p)$。取 $p=x/(1+\lambda\beta)$，便有 $(x-p)/\lambda=\beta p$；由命题 3.3，这个 $p$ 是近端点。按照命题 3.4 证明中的平方恒等式，式（3.2）的右端减左端恰好就是上式左端，即 $\beta\|z-p\|^2/2$。

特别地，取 $z=x$，得到
$$
f(x)-f(p)=\left(\frac1\lambda+\frac\beta2\right)\|x-p\|^2.
$$
固定 $\lambda>0$ 和 $x\ne0$。每个 $\beta>0$ 都使 $x-p\ne0$，而且 $f$ 严格凸：在不同的两端点之间，平方展开给出的弦线与函数值之差是 $\beta\theta(1-\theta)\|u-v\|^2/2>0$，其中 $0<\theta<1$。给定 $c>1$，只要取 $0<\beta<2(c-1)/\lambda$，实际下降量就小于 $c\|x-p\|^2/\lambda$。所以这样的统一提高不成立。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解。** 设 $\delta_i=f(x^i)-f^\star$。由式（3.5），非负项级数 $\sum_{i=1}^{\infty}\delta_i$ 收敛，其部分和不超过 $\|x^0-x^\star\|^2/(2\lambda)$。由式（3.3），$\delta_i$ 从 $i=1$ 开始不增。令 $m=\lfloor k/2\rfloor$，则
$$
(k-m)\delta_k\le\sum_{i=m+1}^k\delta_i.
$$
右端是收敛级数的一段尾和，随 $k\to\infty$ 趋于零。又因为 $k-m\ge k/2$，所以 $0\le k\delta_k\le2\sum_{i=m+1}^k\delta_i\to0$。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解。** 由命题 3.3，每个正步长都给出唯一的有效域内新点。记 $\delta_i=f(x^i)-f^\star$。把第 $i$ 步的式（3.2）用于 $z=x^\star$，乘以 $2\lambda_i$ 后求和，得到
$$
2\sum_{i=1}^k\lambda_i\delta_i
\le \|x^0-x^\star\|^2-\|x^k-x^\star\|^2
-\sum_{i=1}^k\|x^i-x^{i-1}\|^2
\le \|x^0-x^\star\|^2.
$$
由式（3.3），$\delta_i$ 从 $i=1$ 开始不增，故左端至少是 $2\delta_k\sum_{i=1}^k\lambda_i$。这就给出所求不等式。若步长和发散，右端的误差上界趋于零；若每步都有 $\lambda_i\ge\underline\lambda>0$，则部分和至少为 $k\underline\lambda$，因此误差为 $O(1/k)$。

反例取 $f(t)=t^2/2$、$x^0=1$、$\lambda_i=2^{-i}$。最小值为零。按命题 3.3，或按练习 3.2 的二次函数计算，$x^i=x^{i-1}/(1+2^{-i})$。于是由 $1+s\le e^s$，
$$
x^k=\prod_{i=1}^k(1+2^{-i})^{-1}
\ge \exp\left(-\sum_{i=1}^k2^{-i}\right)\ge e^{-1}.
$$
因此误差至少为 $e^{-2}/2$，不会趋于零。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解。** 由命题 3.3，$g_i\in\partial f(x^i)$。在 $x^i$ 和 $x^{i+1}$ 处各写一个定义 3.1 的次梯度不等式并相加，得到
$$
0\le\langle g_i-g_{i+1},x^i-x^{i+1}\rangle
=\lambda\bigl(\langle g_i,g_{i+1}\rangle-\|g_{i+1}\|^2\bigr).
$$
若 $g_{i+1}\ne0$，用柯西–施瓦茨不等式并除以 $\|g_{i+1}\|$，得 $\|g_i\|\ge\|g_{i+1}\|$；若 $g_{i+1}=0$，结论直接成立。

对 $j\ge2$，旧点 $x^{j-1}$ 的目标值有限，式（3.3）给出 $\delta_{j-1}-\delta_j\ge\lambda\|g_j\|^2$。从 $j=i+1$ 加到 $k$，每一项都至少为 $\lambda\|g_k\|^2$，故 $\delta_i-\delta_k\ge\lambda(k-i)\|g_k\|^2$。当 $i=k$ 时两边为零。再对 $i$ 求和，得到
$$
2\lambda\sum_{i=1}^k\delta_i
\ge 2\lambda k\delta_k+\lambda^2 k(k-1)\|g_k\|^2.
$$
另一方面，式（3.5）中的步长平方和是 $\lambda^2\sum_{i=1}^k\|g_i\|^2$，至少为 $\lambda^2 k\|g_k\|^2$。所以式（3.5）推出
$$
\|x^0-x^\star\|^2
\ge 2\lambda k\delta_k+\|x^k-x^\star\|^2+(\lambda k)^2\|g_k\|^2.
$$
把 $g_k$ 的次梯度不等式用于 $x^\star$，得 $\delta_k\le\langle g_k,x^k-x^\star\rangle\le\|g_k\|\|x^k-x^\star\|$。上式最后两个平方之和至少为 $2\lambda k\|g_k\|\|x^k-x^\star\|$，因而至少为 $2\lambda k\delta_k$。这就给出了分母为 $4\lambda k$ 的上界。

为构造等号，取 $\alpha=D/(2\lambda k)$，令 $f(t)=\alpha\max\{t,0\}$，取 $x^0=D$、$x^\star=0$。对 $1\le i\le k$，候选点 $p=D-i\lambda\alpha$ 至少为 $D/2>0$，所以 $f(t)\ge\alpha t=f(p)+\alpha(t-p)$。若旧点是 $D-(i-1)\lambda\alpha$，旧点减去 $p$ 正好是 $\lambda\alpha$。命题 3.3 因此逐步确认这些候选点就是 $x^i$。最后
$$
f(x^k)-f^\star=\alpha\,\frac D2=\frac{D^2}{4\lambda k}.
$$
这里的函数随指定的 $k$ 而变。所以在只固定 $D$ 和 $\lambda$、对所有这类函数作统一估计时，不能把 $1/k$ 改成更小的阶；这与练习 3.3 的固定函数结论并不矛盾。

</div>


## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 解答。** 若 $(y,a)$ 同现有的所有图上点都满足单调性不等式，把它加到现有图中仍单调：新点同自身配对时不等式是 $0\ge0$，同其余点的相互顺序可以交换。极大性迫使它原已在图内。反过来，若存在真包含 $\operatorname{gra}A$ 的单调图，从中取一个不属于 $\operatorname{gra}A$ 的点。它同 $\operatorname{gra}A$ 每个点都满足不等式，因而违反所给条件。

设 $(y_n,a_n)\in\operatorname{gra}A$ 且 $(y_n,a_n)\to(y,a)$ 在乘积范数下成立。固定任意 $(z,b)\in\operatorname{gra}A$，由内积连续性，
$$
\langle y-z,a-b\rangle=\lim_{n\to\infty}\langle y_n-z,a_n-b\rangle\ge0.
$$
由刚证明的判据，$(y,a)\in\operatorname{gra}A$。由于范数拓扑是度量拓扑，序列闭即闭。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 解答。** 设 $(y,a)$ 出现在 $S$ 的某个单调扩张中。若 $y>0$，分别取 $0<z_1<y<z_2$，两处旧值都是 $1$。以 $z_1$ 作比较得到 $a\ge1$，以 $z_2$ 作比较得到 $a\le1$；故 $a=1$。同样在负半轴取两侧点，得 $y<0$ 时只能有 $a=-1$。若 $y=0$，同任意正点、负点比较分别得到 $a\le1$、$a\ge-1$。

因此任何单调扩张都包含在例 2.6 的 $B$ 中。该 $B$ 已经单调，且 $I+\lambda B$ 满射，由定理 4.3 知它极大单调。任何极大单调扩张若真小于 $B$ 就与自身极大性矛盾，所以只有这一种。$y=0$ 时允许取 $a=\pm1$，使 $x=y+\lambda a=\pm\lambda$；唯一性给出 $J_{\lambda B}(\lambda)=J_{\lambda B}(-\lambda)=0$。两端点恰好是要保留在中间闭区间里的点。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 解答。** 在 $C$ 外法锥为空。当 $\langle n,y\rangle<\eta$ 时，若 $a\ne0$，则对足够小的 $t>0$ 有 $y+ta\in C$，也有 $\langle a,(y+ta)-y\rangle=t\|a\|^2>0$。故内部 $N_C(y)=\{0\}$。在边界上，任取 $\langle n,w\rangle=0$，$y+w$ 和 $y-w$ 都在 $C$。法锥不等式要求 $a$ 垂直于所有这样的 $w$，故 $a=t n$（将 $a$ 分解成沿 $n$ 和垂直 $n$ 的分量即可）；再取 $y-n\in C$，得 $t\ge0$。反过来，$t\ge0$ 且 $y$ 在边界时，$tn$ 满足法锥不等式。所以边界值为 $\{t n:t\ge0\}$。

记 $s=\max\{0,\langle n,x\rangle-\eta\}/\|n\|^2$，则 $p=x-sn\in C$。若 $s=0$，$x-p=0$；若 $s>0$，$p$ 位于边界且 $(x-p)/\lambda$ 是 $n$ 的正倍数。因此 $x\in p+\lambda N_C(p)$，唯一性给出 $p=J_{\lambda N_C}x$。对任意 $z\in C$，距离估计中右端减左端为
$$
\|x-z\|^2-\|p-z\|^2-\|x-p\|^2=2s\langle n,p-z\rangle.
$$
当 $x\in C$ 时 $s=0$，所以对任意 $z$ 取等；当 $x\notin C$ 时 $s>0$ 且 $\langle n,p\rangle=\eta$，此时恰在 $z$ 位于边界时取等。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 解答。** 对初始两点作 $x=y+a,v=y-a$，得到 $R(-2)=R(2)=0$。若想在 $x=0$ 添上 $c$，比较其与两处旧值的距离可知 $|c|\le2$ 是必要条件。事实上对任意 $|c|\le2$，定义
$$
R_c(x)=c\max\{1-|x|/2,0\}\qquad(x\in\mathbb R).
$$
绝对值函数和正部函数都为 $1$-Lipschitz，所以 $R_c$ 的 Lipschitz 常数至多 $|c|/2\le1$。它在 $\pm2$ 处为零，在 $0$ 处为 $c$。

逆变换将这些全域映射各自变成单调图 $\{((x+R_c(x))/2,(x-R_c(x))/2):x\in\mathbb R\}$，原两点在每张图中。前一换元坐标 $x$ 取遍 $\mathbb R$，由定理 4.3 知每张图都极大单调。若两个 $c$ 不同，则映射在 $0$ 处不同，故逆变换得到的图也不同。这也说明极大单调扩张一般不唯一。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 解答。** 任取 $x,x'$，记 $y=J_{\lambda A}x$、$z=J_{\lambda A}x'$。由 Minty 满射，两点都有定义；所用箭头分别为 $a=(x-y)/\lambda$、$b=(x'-z)/\lambda$。由假设，
$$
\langle y-z,x-x'\rangle
=\|y-z\|^2+\lambda\langle y-z,a-b\rangle
\ge (1+\lambda\mu)\|y-z\|^2.
$$
若 $y=z$，所需估计显然；否则以 Cauchy–Schwarz 估计左端，再除以 $\|y-z\|$，便得所求 Lipschitz 上界。在任意非零的实 Hilbert 空间上取 $A(y)=\{\mu y\}$，强单调不等式取等。$I+\lambda A$ 为乘以 $1+\lambda\mu$ 的满射，所以 $A$ 极大单调，其预解算子是乘以 $1/(1+\lambda\mu)$，达到上界。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 解答。** $A$ 为零算子，$I+\gamma A$ 处处有唯一逆且 $J_{\gamma A}=I$，由定理 4.3 知 $A$ 极大单调。$Bx=x/\beta$ 在余强单调不等式中取等，唯一解是 $0$。迭代闭式为 $x_k=(1-\gamma/\beta)^k x_0$。若 $0<\gamma<2\beta$，乘子绝对值小于 $1$，故收敛到 $0$；若 $\gamma=2\beta$，迭代点在 $x_0,-x_0$ 间来回，不收敛；若 $\gamma>2\beta$，乘子小于 $-1$，绝对值趋于无穷大。端点的非零初点反例满足定理 5.5 的其余全部假设，所以端点不能普遍并入。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 解答。** 对输入差 $(s,t)$，输出差为 $(s,2t)$。两者的内积是 $s^2+2t^2$，而输出差范数平方的一半是 $\tfrac12s^2+2t^2$，所以可取 $\beta=1/2$。取 $\gamma=1/2$ 时，
$$
(u,v)-\gamma B(u,v)=((u+1)/2,-1).
$$
由命题 4.5，后向一步是投到 $C$；平方距离按两个坐标分离，故投影把每个坐标替换成非负部分。于是 $T(u,v)=(\max\{0,(u+1)/2\},0)$。不动点必须有 $u\ge0,v=0$，这时 $u=(u+1)/2$，所以唯一解为 $(1,0)$。

从 $x_0=(-5,4)$ 出发得到 $x_1=(0,0)$；从这一步起第一坐标非负，故满足 $u_{k+1}=(u_k+1)/2$、$u_1=0$。即 $x_k=(1-2^{-(k-1)},0)$ 对所有 $k\ge1$ 成立。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 解答。** 对解 $p,q$，$-Bp\in A(p)$、$-Bq\in A(q)$。由 $A$ 单调，$\langle Bp-Bq,p-q\rangle\le0$；由 $B$ 的余强单调性，同一项至少为 $\beta\|Bp-Bq\|^2$，故 $Bp=Bq$。

迭代一步是 $x_k-\gamma Bx_k\in x_{k+1}+\gamma A(x_{k+1})$，这正好给出 $a_{k+1}\in A(x_{k+1})$。因此 $a_{k+1}+Bx_{k+1}$ 是包含式在 $x_{k+1}$ 处的一个可行残量向量，且由 $B$ 的 $1/\beta$-Lipschitz 性，
$$
\|a_{k+1}+Bx_{k+1}\|\le
\frac1\gamma\|x_k-x_{k+1}\|+\|Bx_{k+1}-Bx_k\|
\le(1/\gamma+1/\beta)\|x_k-x_{k+1}\|.
$$
故 $x_N$ 处零向量到 $A(x_N)+B(x_N)$ 的距离，不超过这个具体向量的范数，也就不超过 $(1/\gamma+1/\beta)\|x_0-z\|/\sqrt{cN}$，其中 $z$ 为任一解。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 解答。** 写 $U=I+\omega(T-I)$ 和 $\theta=\omega\alpha\in(0,1)$，则 $U=(1-\theta)I+\theta V$，所以它非扩张（对两点差应用三角不等式即可），且 $\operatorname{Fix}U=\operatorname{Fix}T=\operatorname{Fix}V$。对任意共同不动点 $z$，用混合向量的平方恒等式，
$$
\begin{aligned}
\|Ux-z\|^2
&=(1-\theta)\|x-z\|^2+\theta\|Vx-z\|^2-\theta(1-\theta)\|x-Vx\|^2\\
&\le\|x-z\|^2-\frac{\theta(1-\theta)}{\alpha^2}\|x-Tx\|^2.
\end{aligned}
$$
把 $x=x_k$ 代入并相加，得到
$$
\sum_{k=0}^{N-1}\|Tx_k-x_k\|^2
\le\frac{\alpha^2(\|x_0-z\|^2-\|x_N-z\|^2)}{\theta(1-\theta)}.
$$
故 $\|Ux_k-x_k\|=\omega\|Tx_k-x_k\|\to0$。引理 5.4 用于 $U$ 给出弱收敛到一个共同不动点；有限维时为范数收敛，正合原定理的极限结论。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 解答。** 记 $d=x-y$、$b=Bx-By$。由余强单调性，$\|b\|^2\le\langle b,d\rangle/\beta$，因此
$$
\|(I-\gamma B)x-(I-\gamma B)y\|^2
=\|d\|^2-2\gamma\langle b,d\rangle+\gamma^2\|b\|^2
\le[1-\mu\gamma(2-\gamma/\beta)]\|d\|^2.
$$
这里 $2-\gamma/\beta>0$，最后用了强单调性。由 $B$ 的 $1/\beta$-Lipschitz 性，取 $x\ne y$ 有 $\mu\le1/\beta$，故中括号至少为 $(1-\gamma/\beta)^2$，并且严格小于 $1$。记其平方根为 $q$。后向一步非扩张，所以 $\|Tx-Ty\|\le q\|x-y\|$。

从任意点迭代，相邻点距离按 $q^k$ 上界衰减；几何级数收敛，故迭代点组成 Cauchy 列，在 $H$ 中有极限 $z$。$T$ 连续意味着 $Tz=z$；若 $z'$ 也不动，则 $\|z-z'\|\le q\|z-z'\|$，故 $z'=z$。由第 5.2 节的不动点判别，这就是唯一解。逐次用收缩估计有 $\|x_k-z\|\le q^k\|x_0-z\|$；若 $q=0$，第一步便到达解。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**6.1** 两算子单调，且 $I+A,I+B$ 是斜率非零的仿射函数，故由 Minty 定理得极大单调性。由 $x=u+A(u)=3u-1$ 得 $u=(x+1)/3$，第二次输入 $2u-x=(2-x)/3$。解 $2u-x=v+B(v)=2v-2$，得到 $v=(8-x)/6$。于是
$$
Tx=x+\frac{8-x}{6}-\frac{x+1}{3}=\frac{x}{2}+1.
$$
不动点为 $x_\star=2$。由 $x_{k+1}-2=(x_k-2)/2$ 得 $x_k=2+2^{-k}(x_0-2)$。在极限处 $u_\star=v_\star=1$，所用箭头分别是 $A(1)=1$ 与 $B(1)=-1$；主迭代的极限 $2$ 不是零点。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**6.2** 第四章命题 4.5 给出 $J_A=P_C,J_B=P_D$，与 $\gamma$ 无关。给定 $x=(r,t)$，$u=(r,0)$，$2u-x=(r,-t)$，故 $v=(r,1)$，于是 $Tx=(r,t+1)$。从 $x_0=(r_0,t_0)$ 出发有
$$
x_k=(r_0,t_0+k\lambda),\qquad u_k=(r_0,0),\qquad v_k=(r_0,1).
$$
主迭代不收敛，两个投影点始终相距 $1$。$A+B$ 的定义域至多是 $C\cap D$，这里为空，所以没有零点，$T$ 也没有不动点；不满足定理的存在性假设。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**6.3** 令 $S=R_B R_A$、$\alpha_k=\lambda_k/2$，则 $x_{k+1}=(1-\alpha_k)x_k+\alpha_k Sx_k$。非扩张性和三角不等式给出
$$
\begin{aligned}
\|Sx_{k+1}-x_{k+1}\|
&\le\|Sx_{k+1}-Sx_k\|+\|Sx_k-x_{k+1}\|\\
&\le\alpha_k\|Sx_k-x_k\|+(1-\alpha_k)\|Sx_k-x_k\|
=\|Sx_k-x_k\|.
\end{aligned}
$$
因为 $Tx-x=(Sx-x)/2$，所求残差不增。定理的距离下降式逐轮仍成立，故对任意不动点 $z$，
$$
\sum_{k\ge0}\lambda_k(2-\lambda_k)\|Tx_k-x_k\|^2\le\|x_0-z\|^2.
$$
若残差不趋零，它的非增极限为正，权重和发散便与上式矛盾。剩余证明照定理 6.3：有界序列的子列极限是不动点，到该点的距离不增，故整个序列以及两个预解序列都依范数收敛到对应极限。

反例中 $J_A=I,J_B=0$，所以 $T=0$，原问题唯一零点是 $0$。取 $x_0=1$，$\lambda_k=2^{-k-2}$（$k\ge0$），则 $u_k=x_k=\prod_{j=0}^{k-1}(1-\lambda_j)$。由 $(1-a)(1-b)\ge1-a-b$ 对 $a,b\in[0,1]$ 成立，或直接归纳，有限积至少是 $1-\sum_{j=0}^{k-1}\lambda_j\ge 1/2$。因此 $u_k$ 不可能收敛到零点；仅有逐轮 $\lambda_k\in(0,2)$ 还不够。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**6.4** 对 $x=(r,t)$，$J_Ax=P_Cx=(r,0)$。而 $J_By=(y+(1,2))/2$，所以第二次预解得到 $v=((r+1)/2,(2-t)/2)$。代入 $Tx=x+v-u$，
$$
Tx=((r+1)/2,(t+2)/2).
$$
故唯一不动点为 $(1,2)$，并有 $x_k-(1,2)=2^{-k}(x_0-(1,2))$。第一次投影趋于 $(1,0)$。在 $C$ 上目标值是 $((r-1)^2+4)/2$，确实唯一在 $r=1$ 处最小。此处 $B((1,0))=(0,-2)$，相反向量 $(0,2)$ 垂直于 $C$，因而是法锥中允许的箭头。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**6.5** 若 $x\in\operatorname{Fix}T$，则 $R_B R_Ax=x$。令 $y=R_Ax$，可得 $R_By=x$、$R_A R_By=y$，即 $y\in\operatorname{Fix}\widetilde T$。反过来，若 $y\in\operatorname{Fix}\widetilde T$，则 $x=R_By$ 满足 $R_Ax=y$，故 $R_B R_Ax=x$。这两个限制互为逆映射；不需要假设两个反射预解在全空间都可逆。

由 $y=2J_Ax-x$、$x=2J_By-y$，得 $J_Ax=(x+y)/2=J_By$。即交换计算顺序后，对应的不动输入通常改变，但读出的零点相同。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**7.1** 设 $c=3/5$、$s=4/5$，代入两线矩阵得到
$$
T=\frac1{25}\begin{pmatrix}9&-12\\12&9\end{pmatrix},
\qquad x_1=(-12/5,9/5),\qquad P_Ux_1=(-12/5,0).
$$
$\|x_1\|=3$，故 $\|x_1\|/\|x_0\|=3/5$。反序时 $R_U R_V=(R_V R_U)^{\mathsf T}$，所以与旧点取中点得到 $\widetilde T=T^{\mathsf T}$，转向反了但缩放相同，相应主迭代一步是 $(12/5,9/5)$。其投到 $U$ 的值为 $(12/5,0)$；若要读反序算法的第一次预解，则应改投到 $V$，所得为 $(216/125,288/125)$，因为与单位向量 $(3/5,4/5)$ 的内积为 $72/25$。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**7.2** 交集为 $M=\mathbb R e_1$，而 $U+V=\operatorname{span}(e_1,e_2,e_3)$，所以 $N=(U+V)^\perp=\mathbb R e_4$，$F=\operatorname{span}(e_1,e_4)$。在剩余平面 $\operatorname{span}(e_2,e_3)$ 上两线夹角余弦是 $3/5$，即 $c_F=3/5$。由两线矩阵，
$$
x_1=(1,-12/5,9/5,2),\qquad P_Ux_1=(1,-12/5,0,0).
$$
剩余平面的范数由 $5$ 缩到 $3$，继续迭代就按 $(3/5)^k$ 缩小。主迭代极限是 $(1,0,0,2)$，而第一次投影极限是 $(1,0,0,0)$。多出的 $2e_4$ 是共同法向，不影响可行点。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**7.3** $R_U=\operatorname{diag}(1,-1,-1)$、$R_V=\operatorname{diag}(1,1,-1)$，故 $R_VR_U=\operatorname{diag}(1,-1,1)$。所以
$$
T=\operatorname{diag}(1,0,1),\qquad
T_\lambda=\operatorname{diag}(1,1-\lambda,1).
$$
固定空间为 $\operatorname{span}(e_1,e_3)$；从其正交补 $\mathbb R e_2$ 出发一步误差恰乘 $|1-\lambda|$，第 $k$ 步是其 $k$ 次幂。因此 $\lambda=1$ 时一步即可到固定空间。$M=U$，故 $U\cap M^\perp=\{0\}$，没有可选的单位 $u$；定义按约定给出 $c_F=0$，不是拿公共方向算出的 $1$。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**7.4** 平面 $\operatorname{span}(e_1,e_2)$ 与 $\operatorname{span}(e_3,e_4)$ 各自保持，两线余弦分别是 $1/2$、$3/5$，因此普通分裂中对应的范数因子是 $1/2$、$3/5$。两者均非平行也非正交，所以没有额外固定块或单反射变号块。$\lambda=1/2$ 给出 $\lambda(2-\lambda)=3/4$，于是两松弛因子依次为
$$
\sqrt{1-(3/4)(3/4)}=\frac{\sqrt7}{4},\qquad
\sqrt{1-(3/4)(16/25)}=\frac{\sqrt{13}}5.
$$
较大的第二个因子就是 $\rho_{1/2}$，第二平面中任意非零初点都达到它。交替投影从 $U$ 出发，一轮的矩阵在基 $(e_1,e_3)$ 下是 $\operatorname{diag}(1/4,9/25)$，因为先后两次投影各乘相应余弦。因此最坏相对误差因子为 $9/25$，可由 $e_3$ 达到。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**7.5** 以交点 $p=(0,1)$ 为原点，$U=\mathbb R(1,0)$、$V=\mathbb R(1,1)$，故
$$
T=\frac12\begin{pmatrix}1&-1\\1&1\end{pmatrix}.
$$
$x_0-p=(2,2)$，先乘一次 $T$ 得 $(0,2)$，再乘一次得 $(-1,1)$。加回 $p$，得到
$$
x_1=(0,3),\quad x_2=(-1,2),\qquad P_Cx_1=(0,1),\quad P_Cx_2=(-1,1).
$$
第一次投影曾到达交点，下一轮却离开交点。原因是投影到了交集不意味着主迭代点已是不动点。这里 $F=\{0\}$（在线性坐标下），$x_1-p$ 不为零，所以仍会移动。投影序列最后确实收敛到交点，但其到该点的距离不一定每一步都减小。

</div>



## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**8.1** 总价对 $t$ 的一阶条件是 $at+(t-x)/\lambda=0$，二阶导数 $a+1/\lambda>0$，所以唯一最小点为 $p=x/(1+a\lambda)$。将 $x-p=a\lambda x/(1+a\lambda)$ 代回，得到
$$
f_\lambda(x)=\frac{a x^2}{2(1+a\lambda)},\qquad
g_\lambda(x)=\frac{a}{1+a\lambda}x.
$$
梯度是线性函数，任意两个不同点的差商绝对值都是 $a/(1+a\lambda)$，故这就是精确常数。它严格小于 $1/\lambda$，因为 $a\lambda<1+a\lambda$；固定 $\lambda$、让 $a\to\infty$ 时，两者的差趋于零。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**8.2** 示性函数把候选点限制在 $C$ 内，因此 $(\iota_C)_\lambda=d_C^2/(2\lambda)$。平方欧氏距离对两个坐标分别最小化，把 $3$ 截到 $2$，把 $-3$ 截到 $-1$，所以 $p=(2,-1)$。于是
$$
(\iota_C)_\lambda(3,-3)=\frac5{2\lambda},\qquad
\nabla(\iota_C)_\lambda(3,-3)=\frac{(1,-2)}{\lambda}.
$$
再取 $y=(4,-3)$，两点投影都是 $p$，其梯度之差为 $(y-x)/\lambda$，因此精确达到定理 8.3 给出的全局 Lipschitz 上界。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**8.3** 在 $t\ge0$ 上将总价配方：
$$
t+\frac{(t-x)^2}{2\lambda}
=\frac{(t-(x-\lambda))^2}{2\lambda}+x-\frac{\lambda}{2}.
$$
故 $p=\max\{x-\lambda,0\}$，代回得
$$
f_\lambda(x)=
\begin{cases}
x^2/(2\lambda),&x\le\lambda,\\
x-\lambda/2,&x>\lambda.
\end{cases}
$$
固定负数 $x$，第一段使 $f_\lambda(x)\to+\infty=f(x)$；固定 $x=0$，总价恒为零。固定正数 $x$，当 $\lambda<x$ 时用第二段，得到 $f_\lambda(x)\to x=f(x)$。有限值和无穷值都被恢复，但固定步长下包络始终有限。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**8.4** 置 $u=t-3,\ s=x-3$，总价比 $|u|+(u-s)^2/4$ 多常数 $2$。由例题 8.6，包络在 $|s|\le2$ 时为 $2+s^2/4$，在 $|s|>2$ 时为 $1+|s|$。于是按题给顺序，函数值为 $4,2,9/4,3,4$，导数为 $-1,0,1/2,1,1$。最小点是 $x=3$。在 $x=1,5$ 处，一阶导数的两个单侧斜率分别来自常值段 $0$ 和斜率 $1/2$ 的中段，故没有二阶导数；其余点在某个光滑段内部。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**8.5** 用 $z=x$ 作候选点得到 $f_\lambda(x)\le f(x)$。对任意 $z$，记 $d=\|z-x\|$，则
$$
f(z)+\frac{d^2}{2\lambda}\ge f(x)-Ld+\frac{d^2}{2\lambda}
=f(x)-\frac{\lambda L^2}{2}+\frac{(d-\lambda L)^2}{2\lambda}.
$$
取下确界即得上界。对 $L|t|$，近端条件在 $|x|\ge\lambda L$ 时给 $p=x-\lambda L\operatorname{sgn}(x)$，因此总价恰为 $f(x)-\lambda L^2/2$。对于 $|x|<\lambda L$，近端点为 $0$，差值是 $L|x|-x^2/(2\lambda)=\lambda L^2/2-(|x|-\lambda L)^2/(2\lambda)$，严格小于上界。所以等号点恰为 $|x|\ge\lambda L$。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**9.1** 配方得到 $qt-at^2/2=q^2/(2a)-a(t-q/a)^2/2$，故 $f^*(q)=q^2/(2a)$。原近端令 $at+(t-x)/\lambda=0$ 得 $p=x/(1+a\lambda)$；共轭近端令 $q/a+\lambda(q-x/\lambda)=0$ 得 $q=ax/(1+a\lambda)$。所以 $p+\lambda q=x$。分别代入各自总价，
$$
f_\lambda(x)=\frac{a x^2}{2(1+a\lambda)},\qquad
(f^*)_{1/\lambda}(x/\lambda)=\frac{x^2}{2\lambda(1+a\lambda)}.
$$
二者之和是 $x^2/(2\lambda)$，验证了包络恒等式。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**9.2** $C$ 由两个边界射线 $(1,1),(-1,1)$ 非负线性张成：$(s,t)=((t+s)/2)(1,1)+((t-s)/2)(-1,1)$。所以 $C^\circ=\{(u,v):u+v\le0,\ -u+v\le0\}=\{(u,v):v\le-|u|\}$。取 $p=(1,1)$、$r=(1,-1)$，它们分别落在 $C,C^\circ$，且 $p+r=x,\ \langle p,r\rangle=0$。按定理 9.5 的逆向断言，它们是两个投影。其范数平方分别为 $2,2$，相加为 $\|x\|^2=4$。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**9.3** $x/2=(-2,1/2,1)$ 到 $[-1,1]^3$ 的投影是 $(-1,1/2,1)$，由（9.4）得 $p=(-2,0,0)$。直接核对：$(x-p)/2=(-1,1/2,1)$，负的第一坐标要求次梯度为 $-1$，其余两个零坐标允许次梯度在 $[-1,1]$ 内，故确实满足次微分条件。总价为
$$
f_2(x)=\|p\|_1+\frac{\|x-p\|^2}{4}=2+\frac94=\frac{17}{4}.
$$

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**9.4** 由 Cauchy–Schwarz，闭单位球 $B$ 的支持函数是 $\|\cdot\|_2$：$x\ne0$ 时用 $x/\|x\|_2$ 取到，零点则每个候选点都取到。到 $B$ 的投影对球内点保持原值，在球外等于径向单位向量，因为平方距离不小于 $(\|x\|_2-\|z\|_2)^2$，而径向单位向量达到这个下界的最小值。由（9.4），
$$
\operatorname{prox}_{\tau f}(x)=
\begin{cases}
0,&\|x\|_2\le\tau,\\
(1-\tau/\|x\|_2)x,&\|x\|_2>\tau.
\end{cases}
$$
这里 $\|(3,4)\|_2=5$，故 $\tau=2$ 得 $(9/5,12/5)$，$\tau=6$ 得 $(0,0)$。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**9.5** 当 $q<0$ 时，$qz$ 在 $z=1$ 取最大；当 $q\ge0$ 时可在 $z=2$ 取最大。所以 $\sigma_K(q)=q$（$q<0$）或 $2q$（$q\ge0$）。由（9.4），近端点是 $x-P_Kx$，即在 $x<1$ 时为 $x-1$，在 $1\le x\le2$ 时为 $0$，在 $x>2$ 时为 $x-2$。例如 $x=0$ 给 $P_Kx=1$、$\operatorname{prox}_{\sigma_K}(x)=-1$，其内积是 $-1$ 而非零。于是近端分解普遍存在，正交性依赖于本章的锥结构。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**解 10.1。** $A=0$，故 $y=x-\gamma Jx$。因 $J^2=-I$，$Jx-Jy=\gamma J^2x=-\gamma x$，所以 $x^+=x-\gamma Jx-\gamma^2x$。向量 $x,Jx$ 正交且长度相同，因此范数因数为 $\sqrt{(1-\gamma^2)^2+\gamma^2}=\sqrt{1-\gamma^2+\gamma^4}$。取 $\gamma=1/2$ 得 $\sqrt{13}/4$。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**解 10.2。** 在定理 10.1 交叉项估计中，强单调给 $\langle y-z,By-Bz\rangle\ge\mu\|y-z\|^2$，故交叉项多出 $-2\gamma\mu\|y-z\|^2$。令 $s=\min\{1-\gamma^2L^2,2\gamma\mu\}>0$，两项总下降至少 $s(\|x-y\|^2+\|y-z\|^2)\ge(s/2)\|x-z\|^2$。于是 $\|x_n-z\|^2\le(1-s/2)^n\|x_0-z\|^2$。强单调还使零点唯一：用两个零点在 $A+B$ 的图上的单调性即可。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**解 10.3。** $Bx=(1,0)$，所以隐式点是 $y=P_C(x-\gamma Bx)=(-1/2,0)$；这个试探点本来已在 $C$ 内。计算 $By=(1,-1/2)$，故 $x^+=y+(1/2)(Bx-By)=(-1/2,1/4)$，不在 $C$。此问题仍有零点，例如 $(-1,0)$：$-(1,-1)=(-1,1)$ 属于该点的外法锥。阶段离开 $C$ 不妨碍试探点的残量定义。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**解 10.4。** 加总 (10.2) 给 $\sum_{n=0}^{N-1}\|x_n-y_n\|^2\le\|x_0-z\|^2/(1-\gamma^2 L^2)$。其中最小的平方项至多是平均值，再由 (10.3) 乘 $(\gamma^{-1}+L)$ 并对 $z$ 取下确界，得 (10.4)。数值上 $1-\gamma^2L^2=3/4$、$\gamma^{-1}+L=6$，上界为 $4\sqrt3/\sqrt N$。要它不超过 $1/10$，需 $N\ge4800$；这是证书所需步数，不声称实际必须这么多。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**解 10.5。** 写 $c=1+\gamma\alpha>0$，方程为 $(cI+\gamma J)x=w$。乘 $cI-\gamma J$，由 $J^2=-I$ 得 $(c^2+\gamma^2)x=(cI-\gamma J)w$，所以
$$
x=\frac{(cI-\gamma J)w}{c^2+\gamma^2}.
$$
分母严格为正，对任意正步长都有唯一解。这个算子和的预解可在大步长下存在，不表示 (10.1) 的显式校正也可无条件取大步长。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**解 11.1。** 第一种 $P=\begin{pmatrix}4&-2\\-2&2\end{pmatrix}$，首主元 $4>0$，行列式 $8-4=4>0$，故正定。第二种 $P=\begin{pmatrix}2&-2\\-2&2\end{pmatrix}$，行列式为零且二次型 $2(x-p)^2\ge0$，零方向为 $(1,1)$。这样只能给半范数，不能用来控制每个方向的距离。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**解 11.2。** 对 $H(s)=s^2/2$，$\operatorname{prox}_{\lambda H}(v)=v/(1+\lambda)$，这是由一阶导数解线性方程得到。先有 $x^+=(2-0)/(3/2)=4/3$，外推值 $2x^+-x=2/3$；然后 $p^+=(0+(1/2)(2/3))/(3/2)=2/9$。如果忘了外推值，会得到别的对偶步。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**解 11.3。** 无外推时会验出 $\sigma^{-1}(p-p^+)+Kx^+\in\partial G^*(p^+)$，而原预解步要求 $\sigma^{-1}(p-p^+)+Kx^++K(x^+-x)\in\partial G^*(p^+)$。两个量相差 $K(x^+-x)$，它为零时关系完全一致；若次梯度是单值，差为零也是必要的。一般多值时原关系仍可能碰巧成立，但必须验证加上这个差之后也在同一次梯度集中，不能直接套用原证明。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**解 11.4。** 此时 $P=\begin{pmatrix}2&-1\\-1&2\end{pmatrix}$。因此初始差的平方为 $2\cdot2^2-2\cdot2\cdot1+2\cdot1^2=6$。代入 (11.5) 得 $\mathcal L(\bar x_N,0)-\mathcal L(0,\bar p_N)\le3/N$；它只针对这个比较对。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**解 11.5。** 指示函数的共轭为 $G^*(p)=\langle b,p\rangle$，故其近端把输入减去 $\sigma b$，而 $\operatorname{prox}_{\tau F}$ 为恒等。两步为
$$
x^+=x-\tau K^*p,\qquad
p^+=p+\sigma(K(2x^+-x)-b).
$$
令 $p=0$ 且 $Kx=b$，则 $x^+=x$、$2x^+-x=x$，第二步亦给 $p^+=0$，所以这是不动点。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**12.1 解。** $x_0=x_1=1$ 给出 $k=0$ 的基例。若 $x_{2k+1}=1/(2k+1)$，按更新式
$$
x_{2k+2}=\frac{2}{2k+3}-\frac{2k+1}{2k+3}\frac1{2k+1}=\frac1{2k+3}.
$$
下一步则为 $x_{2k+3}=2/(2k+4)-(2k+2)/((2k+4)(2k+3))=1/(2k+3)$。由此两项成对的形式成立。因为 $Tx=-x$，在 $n=2k$ 或 $2k+1$ 的残差同为 $2/(2k+1)$，故 $n\|x_n-Tx_n\|\to2$。这个算法在该例中的残差不是 $o(1/n)$。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**12.2 解。** 对 $z\in C$ 有 $\langle u-p,z-p\rangle\le0$。若 $w=p+s(u-p)$、$0\le s\le1$，则 $\langle w-p,z-p\rangle=s\langle u-p,z-p\rangle\le0$，是 $p=P_Cw$ 的投影判据。初始从 $u$ 出发，假定 $x_n$ 在这条线段上，便有 $Tx_n=p$，所以 $x_{n+1}=p+\alpha_n(u-p)$ 仍在线段上。由归纳，对每个 $n\ge0$ 此式成立，且 $\|x_{n+1}-p\|=\alpha_n\|u-p\|$。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**12.3 解。** 没有任何 $x$ 能使 $x+a=x$，因此不存在固定点。$x_1=u$，而
$$
x_{n+1}-u=\frac{n}{n+2}(x_n-u+a).
$$
若 $x_n-u=(n-1)a/3$（$n\ge1$），则右边等于 $na/3$；归纳得到 $x_n=u+(n-1)a/3$ 对所有 $n\ge1$ 成立。故迭代范数向外增长，残差 $\|x_n-Tx_n\|=\|a\|$ 恒定。没有固定点时，原证明用于控制整条轨道的半径 $R=\|u-P_Cu\|$ 就不存在。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**12.4 解。** 更新成为 $x_{n+1}=\alpha-(1-\alpha)x_n$。这个仿射映射的斜率绝对值为 $1-\alpha<1$，故收敛到其唯一固定点 $x_*=\alpha/(2-\alpha)$。也可直接用 $x_{n+1}-x_* =-(1-\alpha)(x_n-x_*)$ 检验。因为 $\alpha>0$，$x_*>0$；原反射只有零是固定点，所以没有消失的锚定权重留下了偏差。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**12.5 解。** 对任何有限支撑的测试向量 $w$，$\langle z_n,w\rangle$ 是其固定有限坐标和（在 $n$ 足够大以后）乘 $n^{-1/2}$，趋于零。有限支撑向量在 $\ell^2$ 稠密，且 $\|z_n\|=1$，所以同样对任何 $w\in\ell^2$ 都趋于零，即弱收敛。两向量相减只剩 $n^{-1/2}(e_1-e_{n+1})$，残差是 $\sqrt{2/n}\to0$。但范数始终为一，不能强收敛到零。该序列并不按 (12.1) 由一个固定锚点递推，因此不违反定理；它说明了“弱极限是固定点”和“按范数接近该点”是两个结论。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**13.1 解。** 若 $y>0$，$A(y)=\{1\}$，故 $y=x-\lambda$，一致条件是 $x>\lambda$。若 $y<0$，$A(y)=\{-1\}$，故 $y=x+\lambda$，一致条件是 $x<-\lambda$。最后 $y=0$ 时 $A(y)=[-1,1]$，所以当且仅当 $|x|\le\lambda$ 可取这一支。于是
$$
y=\operatorname{sgn}(x)(|x|-\lambda)_+,\qquad
v=\begin{cases}x/\lambda,& |x|\le\lambda,\\ \operatorname{sgn}(x),&|x|>\lambda.\end{cases}
$$
$\|x-y\|=\min(|x|,\lambda)$。只有 $y=0$ 的次梯度集合含零，故精确锚定迭代无论锚点为何都收敛到零。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**13.2 解。** 精确更新 $y=P_{[0,\infty)}(-1)=0$，所以报告点满足 $|\widetilde y-y|=\epsilon$。然而 $\widetilde y<0$，其正规锥 $A(\widetilde y)$ 为空，无法提供任何 $v\in A(\widetilde y)$。真实的配对证书可以报告点 $y=0$ 和数 $v=-1/\lambda$，并核对 $v\in(-\infty,0]$ 以及 $x-y=\lambda v$。在这个例子中范数误差小不是存在算子值的依据。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**13.3 解。** $\nabla f(x)=x+1$，故梯度步给 $2-\frac12\cdot3=1/2$。它已在可行域内，投影后 $y=1/2$。单独的近端梯度映射值 $(x-y)/\lambda=3$；补上梯度变化 $\nabla f(y)-\nabla f(x)=3/2-3=-3/2$ 后，证书 $v=3/2=\nabla f(y)$，确为 $\partial\Phi(1/2)$ 的元素。最优点是 $0$，由次梯度不等式得目标差不超过 $v(y-0)=3/4$；实际值为 $\frac12((3/2)^2-1)=5/8$，符合其上界。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**13.4 解。** 理想迭代全为零；近似序列的每一步都在 $v$ 的方向上。把更新式乘 $(n+1)(n+2)$，可以精确累加
$$
(n+1)(n+2)\widetilde x_{n+1}
=C_0\sum_{j=0}^n jv=C_0\frac{n(n+1)}2v .
$$
故 $\widetilde x_{n+1}=C_0 n v/(2(n+2))\to(C_0/2)v$。只要 $C_0>0$，极限便不是 $P_{\operatorname{Fix}T}u=u=0$，虽然这里所有点都是固定点、残差恒为零。所以足以让误差趋零的逐轮保证，不自动保证最接近参考点这一选择性质。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**13.5 解。** 分子至多 $C_0\sum_{j=1}^n j/(j+1)^\beta$。与求和 $\sum_{j=1}^n j^{1-\beta}$ 比较（或用积分界），当 $0<\beta<2$ 时得到 $O(n^{2-\beta})$，$\beta=2$ 时是 $O(\log(n+1))$，$\beta>2$ 时是 $O(1)$。除以 $(n+1)(n+2)$，依次有 $b_n=O(n^{-\beta})$、$O(\log(n+1)/n^2)$、$O(n^{-2})$。当 $\beta\ge1$ 时这些都不慢于 $1/n$，代入真实残差界 $2b_n+\|x_n-Tx_n\|$ 保住 $O(1/n)$。小于一时这一证明只给较弱的逐点残差界，不能据此断言所有实例就一定慢。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**练习 14.1 题解。** $\bar z=(2+18)/4=5$，故 $Dz=(5,5)$、$R_Dz=(8,4)$。两偏差为 $-3,1$，平方按权相加得 $9/4+3/4=3$。反射把这两偏差同时变号而不动平均。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**练习 14.2 题解。** 和函数导数为 $x+2(x-3)$，故最优点等于 $2$，证书为 $s_1=2,s_2=-2$。固定点候选 $z_i=2-2s_i$ 即 $(-2,6)$。反射输入是 $(6,-2)$，两个近端参数都是 $2$；相应公式为 $u/3$ 和 $(u+12)/5$，恰到 $(2,2)$。更新量皆为零。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**练习 14.3 题解。** 从 $-2$ 出发，独立投影给 $0,1$，等权平均为 $1/2$，不在第二集合。若取 $x=1$，两个投影都固定它，故 $z=(1,1)$ 是乘积映射的固定点；事实上任意 $x\in[1,2]$ 都可这样取。单次独立投影和整个迭代不是同一件事。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**练习 14.4 题解。** 两圆盘只在原点相切，故和函数仅在那里有限。每个 $s_i\in \partial f_i(0)$ 可写成 $-p/2+n_i$，其中 $n_i$ 是该圆盘在原点的法向：次梯度不等式沿从零到任一盘内点的线段取单侧导数，等价于让 $s_i+p/2$ 与所有这些方向的内积非正；反向则由平方函数的切平面不等式得到。两个法锥都在第一坐标轴上，方向相反。因此 $s_1+s_2=-p+n_1+n_2$ 的第二分量为 $-1$，不可能等于零。按定理没有固定点，即使原问题确有最小点。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**练习 14.5 题解。** 将 Fejér 不等式从 $k=0$ 加到 $N-1$，得到 $\sum_{k=0}^{N-1}\|z_{k+1}-z_k\|_w^2\le\|z_0-z^\star\|_w^2$。因此至少一项不超过右端除以 $N$。该项等于 $\sum_i w_i\|q_i-\bar z_k\|^2$，对最大的一项使用 $w_i\ge\min_j w_j$ 并开方即得所需界。这是一次一致性残差的保证，不是最小点距离界。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**练习 15.1 题解。** 普通投影先到 $(0,3)$，再到 $(-3/2,3/2)$，此后点已可行便不动。Dykstra 第一轮的点相同，乘子为 $(1,3/2)$。第二轮访问第一约束，加回 $(1,0)$ 后得 $(-1/2,3/2)$，该点已满足第一约束，故新乘子为零。再加回 $(3/2,3/2)$ 得到 $p$，投影到第二半空间为 $(-1,1)$，新乘子为 $2$。此点满足第一约束，又是到第二半空间本身的最近点，因此也是到交集的最近点，区别于普通投影的极限。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**练习 15.2 题解。** 缩放后对应坐标的乘子变为 $\widetilde\lambda_i=\lambda_i/c$，其他乘子不变。初值满足该关系。坐标修正项的分子乘 $c$、分母乘 $c^2$，故新坐标的整个取最大值表达式是旧表达式除以 $c$。因此 $\widetilde\lambda_i\,\widetilde a_i=\lambda_i a_i$，每步的 $x$ 都相同。可见算法记录的物理修正是向量 $\lambda_i a_i$，而非某一规范所用的乘子数字。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**练习 15.3 题解。** 第一约束已满足，第一次访问不动；第二次访问得到 $\lambda_2=3,x=0$。第二轮第一约束仍不动，第二约束加回修正 $-3$ 再投影，仍得 $\lambda_2=3,x=0$。对任意非负乘子，$d(\lambda)=\tfrac92-\tfrac12(\lambda_1-\lambda_2+3)^2$，故所有最优乘子为 $(t,3+t)$，$t\ge0$。它们给相同的 $x(\lambda)=0$，但乘子不唯一。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**练习 15.4 题解。** 第一轮 $\lambda=(1,3/2)$，且 $v(\lambda)=(5/2,3/2)$。代入得 $d=1+(3/2)\cdot4-\tfrac12((5/2)^2+(3/2)^2)=11/4$。所选可行点 $u=x=(-3/2,3/2)$ 给 $f(u)=17/4$，所以 $\|x-x^\star\|\le\sqrt3$。实际距离为 $1/\sqrt2$，保证允许留有余量。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**练习 15.5 题解。** 因 $a_i\ne0$，该坐标未改动 $x$ 当且仅当未改乘子。一轮全部不动，意味着同一个 $x$ 满足每个投影的可行性和互补性，并有 $p-x=\sum_i\lambda_i a_i$。因此 $(p-x)\cdot(u-x)\le0$ 对任一 $u\in C$ 成立，刻画了最近点。只看一次访问则不够，例如第 15.3 题开头，第一约束访问时不动，但 $x=-3$ 尚违反第二约束。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**解。** 方程 $x=u+\gamma(cu-b)$ 给
$$
J_Ax=\frac{x+\gamma b}{1+\gamma c},\qquad
R_Ax=\frac{1-\gamma c}{1+\gamma c}x+\frac{2\gamma b}{1+\gamma c}.
$$
准确的 Lipschitz 常数是斜率的绝对值。若 $\gamma=1/c$，这一斜率为零，常数项变为 $b/c$，任何输入都送到 $A$ 的唯一零点。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**解。** 写 $A=3I+4\mathcal J$，其中 $\mathcal J(s,t)=(-t,s)$。对任意 $d\ne0$，
$$
\langle Ad,d\rangle=3\|d\|^2,\qquad
\|Ad\|^2=9\|d\|^2+16\|d\|^2=25\|d\|^2.
$$
在任意不同的预解点之差 $d$ 上，这两式同时取等，故 $\|R_Ax-R_Ay\|^2/\|x-y\|^2=(1-6\gamma+25\gamma^2)/(1+6\gamma+25\gamma^2)$。它恰为 (16.2) 的平方。最优 $\gamma=1/5$，因子 $\sqrt{(5-3)/(5+3)}=1/2$。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**解。** 反射在斜率为 $\lambda$ 的坐标上乘 $(1-\gamma\lambda)/(1+\gamma\lambda)$，所以
$$
R_A\big|_{\gamma=1/9}=\operatorname{diag}(4/5,0),\qquad
R_A\big|_{\gamma=1/3}=\operatorname{diag}(1/2,-1/2).
$$
其算子范数分别为 $4/5,1/2$。$1/9$ 是一般类 (16.2) 的最优保证所选步长，但其通用保证 $\sqrt{4/5}$ 并不等于本对角模型在 $1/9$ 时的实际 $4/5$。已知本模型有对称谱信息后，(16.3) 直接给最优步长 $1/\sqrt{1\cdot9}=1/3$。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**解。** $A'(u)=1+3u^2\ge1$，由中值定理 $A$ 是一强单调，却没有统一的 Lipschitz 常数。$u\mapsto u+\gamma Au$ 严格递增且两端趋于相应的无穷大，所以预解全域存在。在 $u=t>0$ 处，相应的输入是 $x=t[1+\gamma(1+t^2)]$；零点对应输入零。反射在这两个输入上的差与原输入差的范数比为
$$
\frac{|1-\gamma(1+t^2)|}{1+\gamma(1+t^2)}\ \longrightarrow\ 1\qquad(t\to\infty).
$$
因此任取 $q<1$ 都不能同时压住所有两点比值。全域严格收缩不能只由强单调性推出。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**解。** $A'(u)=f''(u)=5/2+(3/2)\cos u$，下界一在 $u=\pi$ 取到，上界四在 $u=0$ 取到。(16.3) 选 $\gamma=1/2$，上界 $q=1/3$。对两个预解点 $u,w$，相应输入差为 $(u-w)+\gamma(Au-Aw)$，反射差为 $(u-w)-\gamma(Au-Aw)$。固定 $u$ 后令 $w\to u$，两差的比值趋于
$$
\frac{1-\gamma A'(u)}{1+\gamma A'(u)}.
$$
分母不小于 $1+\gamma$。用 $u=0,\pi$ 两处得到两个符号相反且绝对值均为 $1/3$ 的极限。因此任何全域 Lipschitz 上界都至少是 $1/3$，而 (16.3) 提供这个值；同样的差商说明，对任意其他 $\gamma$，这个具体函数的最佳上界也是两端点绝对值的最大者。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**解。** $J_Ax=(x+1)/3$、$R_Ax=(2-x)/3$；$J_By=(y+2)/2$、$R_By=2$。因此 $Sx=2$ 与输入无关，固定输入 $x_\star=2$，有 $u_\star=J_A2=1$。原方程 $A(u)+B(u)=3u-3=0$ 也确有这个解。$\theta=1$ 的实际因子是零，任意初值一步到达；$\theta=1/2$ 的更新 $x\mapsto(x+2)/2$ 有准确因子 $1/2$。该例只用 $q_A$ 估计通常偏大，因为第二次反射本身就是常值映射。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**解。** 此处 $J_A=3I/4$，故 $R_A=I/2$、$q=1/2$。$B=0$ 时得 $T_\theta=(1-\theta/2)I$，在 $0<\theta\le1$ 时的绝对因子是 $1-\theta/2=|1-\theta|+\theta/2$。$B=N_{\{0\}}$ 时得 $T_\theta=(1-3\theta/2)I$，在 $\theta\ge1$ 时的绝对因子是 $3\theta/2-1=|1-\theta|+\theta/2$。临界值为 $2/(1+1/2)=4/3$；后者在此时为 $-I$，非零初值来回交替，超过该值后斜率小于 $-1$，绝对值每步放大。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**解。** $J_A=2I/3$、$R_A=I/3$、$J_B=I$，故 $S=I/3$、可取 $q=1/3$，$x_\star=u_\star=0$。两次预解给 $u=2x/3$、$v=x/3$，所以 $\|u-v\|=|x|/3$。第一上界为 $2(|x|/3)/(1-1/3)=|x|$；第二上界再乘 $(1+1/2)^{-1}=2/3$，得 $2|x|/3$。两个上界分别等于实际输入误差和实际输出误差，对每个 $x$ 都取等。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**解。** 写 $c=c_\theta$。若 $\eta\ne c$，将和式相乘并错位相减，得
$$
\sum_{j=0}^{n-1} c^{n-1-j}\|e_j\|\le
E\frac{c^n-\eta^n}{c-\eta}.
$$
若 $\eta=c$，每一项的上界都为 $E c^{n-1}$，故和不超过 $E n c^{n-1}$。不相等时，上界为 $O(\max(c,\eta)^n)$，由衰减较慢的因子决定；相等时仍有几何衰减，但出现 $n$ 的额外因子。这些是上界，具体误差若相互抵消可以更小。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**解。** 梯度的最小、最大斜率为一和四，选 $\gamma=1/2$、$q=1/3$。在 $u_\star=(2,0)^{\mathsf T}$，$A u_\star=(0,4)^{\mathsf T}$，其负向量 $(0,-4)^{\mathsf T}$ 属于半平面下边界的外法锥，所以这是原零点。固定输入为 $x_\star=u_\star+\gamma A u_\star=(2,2)^{\mathsf T}$；第一次反射到 $(2,-2)^{\mathsf T}$，第二次投影后反射回 $(2,2)^{\mathsf T}$，验证了固定性。对 $x_0=0$，解 $(I+\gamma A)u=0$ 得 $u=(2/3,-2/3)^{\mathsf T}$（这里表示 $u+\gamma Au=0$）。第一次反射到 $(4/3,-4/3)^{\mathsf T}$，它在 $C$ 外，关于边界反射后得 $x_1=(4/3,4/3)^{\mathsf T}$。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**习题 18.1 解。** 图上 $v=ay$，上确界被积项为 $\langle y,u+a x\rangle-a\|y\|^2$，其最大在 $y=(u+a x)/(2a)$，值为 $\|u+a x\|^2/(4a)$。减去配对 $\langle x,u\rangle$ 后得到 $\|u-a x\|^2/(4a)$，与 $S=aI$、$S^\dagger=I/a$ 的式（18.5）一致。于是 $A^\varepsilon(x)$ 为以 $a x$ 为中心、半径 $2\sqrt{a\varepsilon}$ 的闭球。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**习题 18.2 解。** 令 $h=y-x$、$e=u-Ax$，则 $\langle x-y,u-Ay\rangle=-\langle h,e\rangle+\langle h,Ah\rangle=-\langle h,e\rangle$，因为该旋转反对称。如果 $e\ne0$，取 $h=te$、$t>0$，检验值为 $-t\|e\|^2$，趋于负无穷，必超出任何有限误差。若 $e=0$，检验值处处为零，所以扩大算子仍恰是 $A$。由于每个方向的 $\langle h,Ah\rangle$ 都为零，强单调常数不能取正，这与扩大图的精确性并不矛盾。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**习题 18.3 解。** $Ax=(0,1)$，$S=\operatorname{diag}(2,0)$。第一种残差为 $(2,0)$，在 $S$ 的像内，按式（18.5）最小额度为 $\frac14\cdot\frac{2^2}{2}=1/2$。第二种残差为 $(0,1)$，在核方向非零且不在像内，故没有有限额度。具体取 $y_n=x+(0,n)$、$v_n=Ay_n$，则 $\langle x-y_n,u-v_n\rangle=-n$；任给有限额度，某个 $n$ 即为违反见证。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**习题 18.4 解。** 对 $f$ 的 Fenchel 共轭，$\sup_y(uy-y^2/2)=u^2/2$。次梯度算子是 $I$，练习 18.1 给 $F_{\partial f}(x,u)=(u+x)^2/4$。所以前者的凸代表减去后者恰为 $(x-u)^2/4$，例如 $(1,0)$ 时前者为 $1/2$、后者为 $1/4$。减去同一个 $\langle x,u\rangle=xu$ 不改差；Fenchel 差可提供合法额度，但在本例任何图外点都严格大于最小额度。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**习题 18.5 解。** 上确界只有 $(y,v)=(0,0)$ 一项，故函数恒零。对 $(x,u)=(1,1)$，配对为一，所求函数零小于一，破坏式（18.2）的下界；与唯一图点的检验值却是 $(1-0)(1-0)=1\ge0$，所以它过零额度检验而不在原单点图。恰是由于原图可添上 $(1,1)$ 仍单调，这种故障并不与定理矛盾。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**习题 19.1 解。** 由 $\|u-x\|^2/4$ 可知两份近似点的最小额度都为一。等权平均是 $(1,1)$，各项相对均值的配对是 $(-1)(1)$ 和 $(1)(-1)$，均为负一，故 $\bar\varepsilon=1-1=0$；直接看 $1=A(1)$，确属真图。真图点 $(0,0),(2,2)$ 的平均仍是 $(1,1)$，但两个偏差配对均为一，输运公式给额度一。可见公式永远给一个有效额度，但不一定给最小值。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**习题 19.2 解。** 对 $A=I$，最小额度为 $(u-y)^2/4$，此处等于 $s^2=\varepsilon$，故满足扩大条件。闭合残差 $y+\lambda u-x=s-s=0$。精确点 $(I+A)^{-1}(0)=0$，距离恰为 $|s|=\sqrt{\lambda\varepsilon}$，因此即使完全闭合，尺度 $\sqrt{\lambda\varepsilon}$ 也不能普遍改小。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**习题 19.3 解。** 取 $u=y$ 即真图，最有利的额度为零，且如果该额度不能通过则更大的额度也不能。残差 $u+y-x=\theta x$，计划位移 $y-x=(\theta-1)x/2$。相对误差条件为 $16\theta^2\le(\theta-1)^2$，即 $15\theta^2+2\theta-1\le0$。两根是 $-1/3$、$1/5$，所以容许闭区间 $[-1/3,1/5]$。更新比 $x^+/x=1-y/x=(1-\theta)/2$ 落在 $[2/5,2/3]$，不是把 $y/x$ 当成迭代比。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**习题 19.4 解。** 精确预解为 $x_{k+1}=x_k/(1+\lambda_k)$。利用 $\log(1+t)\le t$（$t\ge0$）与 $\sum_{k\ge0}\lambda_k=1$，有限乘积 $\prod_{k<N}(1+\lambda_k)^{-1}\ge e^{-1}$。因此所有 $N$ 都有 $|x_N|\ge e^{-1}|x_0|>0$。精确步以零残差、零扩大额度满足相对误差式，但 $\lambda_k\downarrow0$ 没有正下界，无法从 $\lambda_k u_k\to0$ 推出 $u_k\to0$。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**习题 19.5 解。** 将式（19.4）在 $k=0,\ldots,N-1$ 求和，$\sum_{k<N}\|y_k-x_k\|^2\le D^2/(1-\sigma^2)$。取一个使该位移最小的指标 $k$，就有 $\|y_k-x_k\|\le D/\sqrt{(1-\sigma^2)N}$。在这一指标，由式（19.3）的残差界和三角不等式，
$$
\|u_k\|\le\frac{(1+\sigma)D}{\lambda_{\min}\sqrt{(1-\sigma^2)N}},\qquad
\varepsilon_k\le\frac{\sigma^2D^2}{2\lambda_{\min}(1-\sigma^2)N}.
$$
两个界都来自同一个最小位移指标：没有分开挑两步，因此是可同时读出的证书。

</div>


## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**练习 20.1 解。** 若 $(x_i,u_i)\in\operatorname{gra}N_C$，则 $x_i,x_{i+1}\in C$，所以每一项 $\langle u_i,x_{i+1}-x_i\rangle$ 已经不大于零，直接给循环单调性。令 $\iota_C$ 在 $C$ 上为零、在 $C$ 外为 $+\infty$。它闭适当且凸；在 $x\in C$ 时，次梯度不等式在 $C$ 内恰是法锥不等式，在 $C$ 外自动成立。故 $N_C=\partial\iota_C$，由推论 20.3 为极大循环单调，并且由次微分的极大单调性也不会有普通单调扩张。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**练习 20.2 解。** $G(x)=\max\{0,x-1,-x-1\}$ 在原点为零，在 $1$ 有次梯度 $1$，在 $-1$ 有次梯度 $-1$，在 $0$ 有次梯度零。这给出包含所给图的一个次微分，故图确实循环单调。路径构造的最小性给 $F\le G$；另一方面长度零路径给 $F\ge0$，从原点经过 $1$ 或 $-1$ 再到 $x$ 的两条路径分别给 $F\ge x-1$ 与 $F\ge -x-1$。故 $F=G$。函数 $x^2/2$ 也在零点归一化并逐一实现给定斜率，但它与 $G$ 不同，说明三点只限制了次微分的一部分。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**练习 20.3 解。** 对 $h=x-y$，$\langle Ah,h\rangle=\|h\|^2+\langle Rh,h\rangle=\|h\|^2$，故强单调常数恰为一。令 $\theta=2\pi/m$，连续顶点满足 $x_{i+1}=\cos\theta\,x_i+\sin\theta\,R x_i$。因 $x_i,Rx_i$ 正交且范数一，逐边累积量是
$$
\langle (I+R)x_i,x_{i+1}-x_i\rangle=\cos\theta-1+\sin\theta .
$$
故左侧总值为 $m(\cos\theta-1+\sin\theta)$。取 $m=6$，这等于 $3(\sqrt3-1)>0$，违反循环单调性。增加一份严格的正对称部分虽保证强单调，却不能取消绕闭路的旋转贡献。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**练习 20.4 解。** 原矩阵对称，顺序主子式为 $2$ 与 $5$，故正定。命题 20.4 给循环单调性；梯度势为
$$
F(x_1,x_2)=\tfrac12(2x_1^2+2x_1x_2+3x_2^2).
$$
积分 $\int_0^1\langle A(tx),x\rangle\,dt$ 表明在零点归一化后它唯一。换号后的矩阵不对称，但 $\langle A h,h\rangle=2h_1^2+3h_2^2\ge2\|h\|^2$，仍强单调；因为不自伴，按命题 20.4 失去循环单调性，也不可能仍是凸可微函数的梯度。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**练习 20.5 解。** 对每个 $\lambda>0$，次微分图相等给 $\operatorname{prox}_{\lambda f}=\operatorname{prox}_{\lambda g}$。由第 8 章，$f_\lambda$ 与 $g_\lambda$ 的梯度相同，故差在连通的全空间为常数 $c_\lambda$（可沿任意线段积分）。取一个共同的近端点 $p$，它位于两个函数的有效域内。用 $p$ 来读这份常数且令 $\lambda\downarrow0$，由第 8 章的点态恢复可知 $c_\lambda\to c=f(p)-g(p)$。对每个 $x$，从 $f_\lambda(x)=g_\lambda(x)+c_\lambda$ 再取极限，得到 $f(x)=g(x)+c$，包括 $g(x)=+\infty$ 的情形。这要求两份完整次微分图相等；第 20.2 题只要求它们都包含三个给定图点。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**练习 21.1 解。** 三个特征值分别为 $1/2,0,1$，位移为 $(1,2,-1)$。由式（21.7），可取
$$
f(p)=\tfrac12p_1^2-2p_1+p_3+\iota_{\{p_2=2\}}(p).
$$
加入 $\tfrac12\|p-x\|^2$ 后，第二坐标固定为二；第一坐标的导数为 $2p_1-2-x_1$，第三坐标的导数为 $1+p_3-x_3$。使导数为零给 $p_1=x_1/2+1$、$p_3=x_3-1$，加上第二坐标正是 $T$。平方项使这个子问题的解唯一。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**练习 21.2 解。** 写 $h=x-y$，有 $h\perp Rh$ 且 $\|Rh\|=\|h\|$。因此
$$
\|Th\|^2=(1/4+1/16)\|h\|^2=\tfrac5{16}\|h\|^2,\qquad
\langle Th,h\rangle=\tfrac12\|h\|^2 .
$$
所以它牢固非扩张，甚至对非零 $h$ 严格满足式（21.2）。然而 Jacobian 是常矩阵 $\tfrac12 I+\tfrac14 R$，由于 $R^\top=-R$ 且 $R\ne0$，它不对称。定理 21.2 因此排除近端表示。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**练习 21.3 解。** 取 $f(p)=|p|$，其在正、负半轴的次微分分别为 $\{1\}$、$\{-1\}$，在原点为 $[-1,1]$。若 $x>1$，$p=x-1>0$ 且 $x-p=1$；若 $x<-1$，$p=x+1<0$ 且 $x-p=-1$；若 $|x|\le1$，$p=0$ 且 $x-p=x\in[-1,1]$。三种情形都符合 $x-p\in\partial f(p)$，故恰得到 $T$，并不需要在拐点使用 Jacobian。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**练习 21.4 解。** $T'(x)=1/(1+x^2)\in(0,1]$，一维中对称性自动成立，故它可作近端映射。反求目标时，对 $|p|<\pi/2$ 有 $x=\tan p$，想要 $f'(p)=\tan p-p$。积分取
$$
f(p)=-\log\cos p-\tfrac12 p^2\quad (|p|<\pi/2),
$$
并在其余点取 $+\infty$。有效域内 $f''(p)=\tan^2 p\ge0$，到两端函数趋于 $+\infty$，故延拓闭适当且凸。对任意实 $x$，$p=\arctan x$ 位于有效域且 $f'(p)=x-p$，于是近端条件成立。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**练习 21.5 解。** $D(I-T)=I-D T$ 仍对称，特征值从 $\tau$ 变为 $1-\tau$，因此仍在 $[0,1]$。若 $p=\operatorname{prox}_f(x)$，置 $u=x-p$。由 $u\in\partial f(p)$ 和第 9 章的共轭次梯度关系，$p\in\partial f^*(u)$。因为 $p=x-u$，近端刻画给 $u=\operatorname{prox}_{f^*}(x)$，从而得到公式，不必假设可微。对题给截断映射，$f=\iota_{[-1,1]}$，因为近端步就是往区间的最近点投影。其共轭为 $f^*(u)=\sup_{|p|\le1}up=|u|$。于是 $x-T(x)=\operatorname{sgn}(x)\max\{|x|-1,0\}$，与第 21.3 题算出的近端映射吻合。

</div>


## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**22.1** 令 $p=J_hx$、$q=J_hy$，则 $(x-p)/h\in Ap$、$(y-q)/h\in Aq$。强单调给
$$
 \langle x-y,p-q\rangle\ge(1+hm)\|p-q\|^2.
$$
用 Cauchy–Schwarz 并在 $p\ne q$ 时约去一次距离，得到所需界；相等时不等式平凡。将 $h=t/n$ 的每步界相乘再取极限，$(1+tm/n)^{-n}\to e^{-mt}$，得到半群指数收缩。此论证对闭包内的初值仍成立，因为乘积极限已经扩展到那里。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**22.2** $J_h=(1+ch)^{-1}I$，乘积给 $S(t)=e^{-ct}I$。令 $d=ct\ge0$，由 $0\le x-\log(1+x)\le x^2/2$，
$$
 0\le d-n\log(1+d/n)\le d^2/(2n).
$$
将 $(1+d/n)^{-n}$ 写成 $e^{-d}$ 乘这个小非负指数的指数函数，得差为 $O_d(n^{-1})$。一般估计 (22.4) 只承诺 $O(n^{-1/2})$ 上界，不要求每个例子都达到这个阶；标量线性算子在这里实际更快。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**22.3** $\langle Rx,x\rangle=0$，因而 $A$ 单调。$(I+h\omega R)^{-1}=(I-h\omega R)/(1+h^2\omega^2)$，全定义，故由 Minty 得极大性。用复数识别平面，这次更新乘 $(1+ih\omega)^{-1}$，所以长度比为 $(1+h^2\omega^2)^{-1/2}$，角度为 $-\arctan(h\omega)$。取 $h=t/n$，总长度比的对数为 $-\tfrac n2\log(1+t^2\omega^2/n^2)\to0$，总角度趋于 $-t\omega$。故连续流是保长度的顺时针旋转，离散一步的衰减不是原流的耗散。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**22.4** 对固定的 $(y,b)\in\operatorname{graph}A$，有 $\langle a_j-b,x_j-y\rangle\ge0$。将 $x_j-y$ 拆为 $x-y$ 和 $x_j-x$；第一项用弱收敛，第二项大小至多 $\|a_j-b\|\|x_j-x\|\to0$，因为弱收敛序列有界。于是极限 $(x,a)$ 与任一图点均单调相容，由极大性在图内。若两边都弱收敛，第二项的估计不再趋零。在 $\ell^2$ 中两边同时取 $e_j\rightharpoonup0$，内积恒为一而极限的内积是零，说明弱—弱配对不能照该方法过极限。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**22.5** 预解关系 $x-p\in h(1+N_C(p))$ 等同于 $x-h-p\in N_C(p)$，所以 $p=P_C(x-h)=\max(0,x-h)$，也验证了满射判据所用的全定义性。对 $x_0\in C$，$n$ 次等宽步得 $\max(0,x_0-nh)$，所以 $S(t)x_0=\max(0,x_0-t)$。当 $x_0>0$，它在 $t=x_0$ 左导数为 $-1$、右导数为零，不可微。抵达以后 $u=0,u'=0$；而 $N_C(0)=(-\infty,0]$，取其中的 $-1$ 即可使 $0\in1+N_C(0)$，故图关系在后段成立。

</div>

## 第二十三章

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**23.1** 在 $u>0$ 时，$u'=-(u+\gamma)$，解为 $(x_0+\gamma)e^{-t}-\gamma$；首次到零时间为 $t_*=\log(1+x_0/\gamma)$。以后留在零点，因为 $0\in\partial f(0)=[-\gamma,\gamma]$。因此轨道是 $\big((x_0+\gamma)e^{-t}-\gamma\big)_+$。在 $t<t_*$，$d f(u(t))/dt=(u+\gamma)u'=-(u+\gamma)^2=-|u'|^2$。到达后的能量和速度都为零；单个折点不妨碍绝对连续的积分恒等式。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**23.2** $u'=-mu$，所以 $u(t)=e^{-mt}x_0$。到零点的距离等于 $e^{-mt}\|x_0\|$，目标误差等于 $e^{-2mt}m\|x_0\|^2/2$，两条指数估计均取等。对 $s\le t$，
$$
 \int_s^t\|u'(r)\|^2\,dr
 =m^2\|x_0\|^2\int_s^t e^{-2mr}\,dr
 =\tfrac m2\|x_0\|^2(e^{-2ms}-e^{-2mt}),
$$
正好等于两时刻目标之差。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**23.3** 最小点满足 $B^{\mathsf T}(Bx_*-y)=0$；在有限维，先将 $y$ 正交投影到 $\operatorname{ran}B$ 即可得到这样的点。设 $w=u-x_*$，则 $w'=-B^{\mathsf T}B w$，所以 $w(t)=e^{-tB^{\mathsf T}B}(x_0-x_*)$。谱分解中所有正特征值方向衰减，零空间为 $\ker B$ 且该分量不变。因此极限为 $x_*+P_{\ker B}(x_0-x_*)$。全部最小点构成 $x_*+\ker B$，这个式子正是仿射集合上的正交投影；当初值在核方向有所偏移时，它不等于先选的 $x_*$。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**23.4** 对 $x\in V$，$\partial f(x)=c+V^\perp$：只需在 $V$ 内比较，该比较要求次梯度与 $c$ 的差与 $V$ 正交。轨道留在 $V$ 时，$-u'$ 必属于 $V$，从图上唯一选到 $P_Vc$，故 $u(t)=x_0-tP_Vc$。其能量为 $\langle c,x_0\rangle-t\|P_Vc\|^2$，正好以恒定速度平方消耗。若 $P_Vc\ne0$，沿着该轨道目标趋于负无穷，没有最小点，所以 (23.3) 无从应用。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**23.5** 最小点为零，初始距离为一。梯度为 $x/(2T)$，Lipschitz 常数至多 $1/2$。轨道 $u(t)=e^{-t/(2T)}$，故在时刻 $T$，
$$
 f_T(u(T))-\min f_T=\frac{1}{4eT}.
$$
这给固定距离和统一上界内一族问题的 $1/T$ 量级下界，因而不能仅靠这些控制量获得对全族都更快的阶。对每一个固定 $T$ 的函数，若让实际运行时间继续趋于无穷，它仍有自己的指数率；这与比较不同函数、观察时刻也随之变化的结论不矛盾。

</div>

## 第二十四章

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**24.1** 预解为 $R_h^{(j)}x=x/(1+h\alpha_j)$，半群为 $S_j(t)x=e^{-t\alpha_j}x$，极限同理。因为 $\alpha_j,\alpha\ge0$，对任意 $t\in[0,T]$，
$$
 \|e^{-t\alpha_j}x_j-e^{-t\alpha}x\|
 \le \|x_j-x\|+T|\alpha_j-\alpha|\|x\|.
$$
第二项来自指数函数关于参数的导数绝对值不超过 $t$；因此在整个时间区间同一个误差界成立。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**24.2** 令 $P_jx=\langle e_j,x\rangle e_j$。只有第 $j$ 个坐标改变：
$$
   R_h^{(j)}=I-\frac{h n_j}{1+h n_j}P_j,\qquad
   S_j(t)=I-(1-e^{-t n_j})P_j .
$$
从任何固定 $x\in\ell^2$ 出发，两项差分别有上界 $|\langle e_j,x\rangle|$，半群估计还对时间一致，所以都趋零。但 $P_j$ 的算子范数为 $1$，并在 $e_j$ 上取等。因此 $\|S_j(t)-I\|=1-e^{-t n_j}\to1$ 对每个固定 $t>0$ 成立；这点上不是算子范数收敛。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**24.3** 先用 (24.1) 知道 $R_{1/k}x\to x$。每个固定 $k$ 又有 $R_{1/k}^{(j)}x\to R_{1/k}x$；选一列严格递增的阈值 $N_k$，使得 $j\ge N_k$ 时距离不超过 $1/k$。在 $N_k\le j<N_{k+1}$ 取 $x_j=R_{1/k}^{(j)}x$（有限前缀取任一正尺度的预解）。每个输出属于对应算子定义域，且 $\|x_j-x\|\le 1/k+\|R_{1/k}x-x\|\to0$。不存在某个固定点必须同时属于两个算子定义域的要求。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**24.4** 记 $K=\lceil T/h\rceil$。式 (24.3) 的逐步比较给两条折线每个对应节点的误差至多 $\|x_j-x\|+K\eta$，线段内的误差是端点差的凸组合所控制，所以同样成立。两份统一速度界用于 (22.4)，各付出 $2M\sqrt{Th}$。合并得
$$
    \sup_{0\le t\le T}\|S_j(t)x_j-S(t)x\|
                \le \|x_j-x\|+K\eta+4M\sqrt{Th}.
$$
误差并非只加一次：在最坏估计中，每次更新都可能引入同方向的偏差。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**24.5** 若 $x\in\operatorname{dom}F$，记 $y_h=J_h^F x$。有 $(x-y_h)/h\in\partial F(y_h)$，故 $y_h\in\operatorname{dom}\partial F$。设 $F(z)\ge b+\langle c,z\rangle$，记 $r_h=\|x-y_h\|$。将 $x$ 当作近端目标的候选，得
$$
  \frac{r_h^2}{2h}\le F(x)-b-\langle c,x\rangle+\|c\|r_h
       \le F(x)-b-\langle c,x\rangle+\frac{r_h^2}{4h}+h\|c\|^2 .
$$
所以 $y_h\to x$。这证明 $\operatorname{dom}F\subset\overline{\operatorname{dom}\partial F}$；反向闭包包含来自 $\operatorname{dom}\partial F\subset\operatorname{dom}F$。已知定义域上的轨道收缩，因此对闭包内初值取强逼近就得到唯一的连续延拓轨道。

</div>

## 第二十五章

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**25.1** 乘 $u'+mu=f$ 以 $e^{mt}$，积分后得到题中式。取实数初值 $x\ge y$，外力差 $f-g\ge0$ 几乎处处；例如 $x=1,y=0$、$f=1,g=0$。两条轨道之差等于 $e^{-mt}(x-y)$ 加非负的加权积分，故取绝对值时没有抵消，比较式在全部时间取等。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**25.2** 无约束轨迹三段分别为 $1-2t$、$t-2$、$-2(t-2)$。保持最大历史缺口，得到
$$
\begin{array}{c|c|c}
 \text{时段}& u(t)& r(t)\\ \hline
 [0,1/2]&1-2t&0\\
 [1/2,1]&0&2t-1\\
 [1,2]&t-1&1\\
 [2,5/2]&5-2t&1\\
 [5/2,3]&0&2t-4
\end{array}
$$
端点值一致。墙施加非零反力时 $r'>0$，这出现在 $(1/2,1)$ 和 $(5/2,3)$；其余时段虽可能保留先前累计的 $r$，但没有新增反力。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**25.3** 零外力解一直为零。第一种脉冲解为 $j\min(t,j^{-2})$，最大距离为 $1/j$，故一致趋零，虽然 $\|f_j\|_\infty=j$。第二种的脉冲解为 $j\min(t,j^{-1})$，最大距离恒为 $1$。对每个固定 $t>0$ 解趋于 $1$，而初值一直为零；逐点极限不连续，不可能是该区间上的一致极限。可积误差的范数第一种为 $1/j$，第二种为 $1$，正好解释区别。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**25.4** 将坐标减去各自墙的位置，使两条轨道都遵守同一个 $N_{[0,\infty)}$。用 (25.3) 再把墙位置加回，所得一致误差不超过
$$
    |b_j-b|+|(x_j-b_j)-(x-b)|+\|f_j-f\|_{L^1}.
$$
也可从 (25.5) 得到更紧的界：若 $F(t)=\int_0^t f$，原坐标的解等于 $x+F(t)$ 与 $b+\max_{0\le s\le t}\int_s^t f$ 两者的较大值。两项分别改变不超过 $|x_j-x|+\|f_j-f\|_{L^1}$ 和 $|b_j-b|+\|f_j-f\|_{L^1}$，于是可用二者的最大值。法锥预解为投影 $w\mapsto \max(w,b_j)$，与极限投影的差在每个输入处至多 $|b_j-b|$；配上初值和外力的收敛，即核对推论 25.2 的条件。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**25.5** 从时间 $t_0$ 重新比较两条轨道。之后外力相同，故 (25.4) 给
$$
 \|u(t)-v(t)\|\le e^{-m(t-t_0)}\|u(t_0)-v(t_0)\|.
$$
这一重起点论证对温和解也成立：分段常值拼接能在 $t_0$ 分段后照做，再让外力的 $L^1$ 和轨道的一致极限传递这一性质。若只取 $m=0$，只能保证不增；例如 $A=0$ 且 $t_0$ 以后两份外力相同，轨道已有的非零差保持不变。

</div>

## 第二十六章

[返回本章](26_minimal_displacement_and_nonexpansive_orbit_drift.md)

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**26.1** 对任意 $x,y$，$Tx-Ty=x-y$，所以牢固非扩张不等式取等号：
$$
 \|Tx-Ty\|^2=\langle Tx-Ty,x-y\rangle .
$$
而 $D(x)=x-Tx=b$ 对全部 $x$ 成立，故位移闭值域只有 $\{b\}$，最小位移向量 $v=b$。递推给 $T^nx=x-nb$，从而
$$
 \frac{x-T^nx}{n}=b,\qquad T^nx-T^{n+1}x=b .
$$
两种极限从第一步起已经精确成立。若 $b=0$，$T$ 是恒等映射，每一点皆不动点；若 $b\ne0$，则 $x=Tx$ 不可能。这是确定的线性漂移情形。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**26.2** 由于 $Tx-Ty=-(x-y)$，距离恰好保持，故 $T$ 非扩张。对不同 $x,y$，牢固非扩张不等式会要求 $\|x-y\|^2\le-\|x-y\|^2$，显然不成立。位移 $D(x)=2x$ 的值域为整个 $H$，所以 $v=0$。对于 $x\ne0$，
$$
 T^nx=(-1)^n x,\qquad
 \frac{x-T^nx}{n}=\frac{1-(-1)^n}{n}x\to0 .
$$
但单步位移为 $T^nx-T^{n+1}x=2(-1)^nx$，在两个不同向量之间往复，不收敛。该例恰好区分定理 26.3 的一般非扩张结论和定理 26.4 的牢固非扩张结论。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**26.3** 解 $p=\alpha p+b$ 得唯一不动点 $p=b/(1-\alpha)$。递推式 $T(x)-p=\alpha(x-p)$ 给
$$
 T^nx=p+\alpha^n(x-p).
$$
故 $D(T^nx)=(1-\alpha)\alpha^n(x-p)\to0$，平均位移亦趋零。因为 $D(p)=0$，最小位移向量是零。又 $Tx-Ty=\alpha(x-y)$，牢固非扩张条件等价于 $\alpha^2\le\alpha$，确实成立。

当 $\alpha=1$，$T(x)=x+b$，变为平移。此时 $v=-b$，$T^nx=x+nb$；若 $b\ne0$ 则没有不动点且线性逃逸，若 $b=0$ 则每一点不动。即使所有 $\alpha<1$ 的参数实例都有解，当参数趋近临界值一时，最终系统的固定点存在性仍可能改变。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**26.4** 因为 $P_S a=a$ 对任意 $a\in S$ 成立，所以有不动点，$v=0$。投影是幂等的，即 $T^nx=P_Sx$ 对全部 $n\ge1$。因而 $D(T^nx)=0$ 对 $n\ge1$ 成立。两条轨道的位移差只有 $n=0$ 的一项可能不为零，其平方和为
$$
 \sum_{n=0}^\infty\|D(T^nx)-D(T^ny)\|^2
 =\|(x-P_Sx)-(y-P_Sy)\|^2 .
$$
由正交投影的牢固非扩张等价式，该数不超过
$$
 \|x-y\|^2-\|P_Sx-P_Sy\|^2\le\|x-y\|^2 .
$$
这就是望远镜能量界的直接特例；若两个点的投影恰好相同，且两点不同，则级数界取等号。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**26.5** 由命题 26.5，$x_n\to+\infty$。置 $z_n=e^{x_n}$ 得到
$$
 z_{n+1}-z_n
 =\frac{z_n}{1+z_n}
   \frac{e^{1/(1+z_n)}-1}{1/(1+z_n)}.
$$
两因子均趋于一，所以差分趋于一。按望远镜求和，
$$
 \frac{z_n}{n}=\frac{z_0}{n}
 +\frac1n\sum_{j=0}^{n-1}(z_{j+1}-z_j)\longrightarrow1 .
$$
取对数即得 $x_n-\log n=\log(z_n/n)\to0$。残差 $\|D(x_n)\|=1/(1+z_n)\to0$，所以这些状态确实给出精度不断提高的近似不动点序列；然而状态自身趋于无穷，其没有有限范数极限，也不可能找到真正的不动点。近似残差收敛与状态收敛是两件不同的事。

</div>

## 第二十七章

[返回本章](27_inconsistent_douglas_rachford_gap_and_bounded_shadows.md)

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

**27.1** 对平面坐标 $(s,t)$，
$$
 P_A(s,t)=(s,0),\quad R_A(s,t)=(s,-t),
 \quad P_B R_A(s,t)=(s,h).
$$
因此
$$
 T(s,t)=(s,t)-(s,0)+(s,h)=(s,t+h).
$$
从初值 $x_0=(s_0,t_0)$ 出发，$x_n=(s_0,t_0+nh)$；两组影点恒为 $a_n=(s_0,0)$、$b_n=(s_0,h)$。几何间隙闭集为 $A-B=\mathbb R\times\{-h\}$，故距原点最近的向量为 $v_{AB}=(0,-h)$。所有单步位移恰为该向量，而轨道 $x_n/n$ 趋于 $(0,h)=-v_{AB}$。内部状态线性逃逸，但两个影点始终已经是一对最优点，因为任何横坐标相同的点对都实现距离 $h$。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

**27.2** 对单点集合，$P_Ax=a$、$P_Bx=b$ 与输入无关，因此
$$
 R_A x=2a-x,\qquad R_B R_Ax=2b-(2a-x)=x+2(b-a).
$$
平均后 $Tx=x+b-a$，故 $x_n=x_0+n(b-a)$。值域 $\operatorname{ran}(I-T)=\{a-b\}$，与差集 $A-B$ 恰相同。唯一最近点对就是 $(a,b)$，两组影点从一开始便固定于它们。最小间隙长度为 $\|a-b\|>0$，内部轨道按照 $-v=b-a$ 的方向线性逃逸；这再次说明不能把内部状态的有界性当作影点解成功的必要条件。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

**27.3** $A$ 是闭线性子空间。函数 $s\mapsto e^{-s}$ 连续且二阶导数 $e^{-s}>0$，故它的上图 $B$ 是闭凸集。它要求纵坐标至少为正的 $e^{-s}$，故与 $A$ 无交。对任意实 $s$，点对 $(s,0),(s,e^{-s})$ 属于相应集合，距离为 $e^{-s}\to0$ 当 $s\to+\infty$，所以 $\delta=0$。若距离取到零，则两个点重合，给出交点，矛盾。于是最小间隙不取到，但 $v_{AB}=0$。

推论 27.3 给 $a_n-b_n\to0$ 以及 $x_n/n\to0$；它没有给出 $x_n$ 的有界性。推论 27.5 给
$$
 \|a_n\|\to\infty,\qquad\|b_n\|\to\infty .
$$
因此虽有间隙趋零，却不存在一个恢复到有限位置的最近点对。若内部状态有有界子列，则投影非扩张和 $P_B R_A$ 非扩张会使对应影点也有界，矛盾；所以内部状态也没有有界子列，只是其平均线性速度为零。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

**27.4** 对 $x=(s,t)$，$a(x)=(s,0)$ 而 $b(x)=(0,h)$。因而
$$
 T(s,t)=(s,t)-(s,0)+(0,h)=(0,t+h).
$$
从初值 $(s_0,t_0)$ 出发，第一步以后 $x_n=(0,t_0+nh)$（$n\ge1$）。第一组影点为 $a_0=(s_0,0)$，而 $a_n=(0,0)$ 对 $n\ge1$；第二组影点始终为 $(0,h)$。距离 $\|(s,0)-(0,h)\|=\sqrt{s^2+h^2}$ 显然在 $s=0$ 唯一最小，因此最近点对唯一，并且两组影点最迟一步后就精确达到它。内部轨道线性逃逸，间隙向量在第一步后已经等于 $(0,-h)$，为最小位移向量。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

**27.5** 试探点对给目标值上界
$$
 C=(21/10)^2+(1/100)\cdot10
   =\frac{451}{100}.
$$
于是 $C-\delta^2=51/100$。定理 27.2 的投影平方估计给
$$
 \|(a_\epsilon-b_\epsilon)-v_{AB}\|
 \le \frac{\sqrt{51}}{10}.
$$
两组点的附加位移误差满足
$$
 \|P_B(R_A x_\epsilon)-b_\epsilon\|
 \le \sqrt{5\epsilon(C-\delta^2)}
 =\frac{\sqrt{255}}{100}.
$$
由位移恒等式与三角不等式，
$$
 \|(I-T)x_\epsilon-v_{AB}\|
 \le\frac{\sqrt{51}}{10}+\frac{\sqrt{255}}{100}.
$$
这些是对精确正则化最小点及其构造的位移的确定上界。若只知道某个候选点对达到了同样的目标值，并不等于该候选满足正则化问题的一阶法锥条件，因此不能随意将上述构造用于未经最优性核验的点对。

</div>

## 第二十八章

[返回本章](28_resolvent_averages_and_inverse_duality.md)

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

**28.1** 两个预解分别为 $J_1x=x/2$、$J_2x=x/4$，所以平均映射为
$$
 Jx=\frac12\cdot\frac x2+\frac12\cdot\frac x4=\frac{3x}{8}.
$$
逆映射为乘以 $8/3$；由 (28.1) 得 $R=J^{-1}-I=(5/3)I$。直接算子平均却是 $(I+3I)/2=2I$，其预解为 $x/3$，不同于 $3x/8$。平均前做不做预解，给出的关系一般不同。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

**28.2** 法锥关系的预解是单点投影，两个映射分别恒为零和四。平均映射恒为 $(1/4)0+(3/4)4=3$。由逆图构造
$$
 \operatorname{gra}R=\{(3,(x-3)/\gamma):x\in\mathbb R\}=\{3\}\times\mathbb R.
$$
它是单点 $\{3\}$ 的法锥关系，定义域为 $\{3\}$，在三处取值为整个实直线，零点集为 $\{3\}$。然而两个原关系的零点集互不相交，所以这个零点是折中位置而非公共零点。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

**28.3** 由定理 28.4，
$$
 \theta=\frac12\cdot1+\frac12\cdot\frac14=\frac58,
 \qquad\mu_{\mathrm{eff}}=\theta^{-1}-1=\frac35.
$$
所以可保证预解平均至少为 $3/5$-强单调关系。即使第一个输入没有正强单调常数，另一个输入的正强单调性仍能使平均关系严格强单调。该下界可由 $A_1=0,A_2=3I$ 达到。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

**28.4** 原关系的逆分别为 $I$ 与 $(1/3)I$，其预解乘数分别为 $1/2$、$3/4$。平均预解的乘数为 $5/8$，所恢复的关系乘数为 $8/5-1=3/5$。第一题已知原平均关系为 $(5/3)I$，其逆恰为 $(3/5)I$。二者一致，验证了互逆尺度的反演公式，在本题中两个步尺度均为一。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

**28.5** 对非空闭凸集，法锥关系的零点集是集合自身，预解等于正交投影，因而 $\operatorname{Fix}P_{C_i}=C_i$。取某个 $p\in\cap_i C_i$。若 $z=\sum_i\lambda_iP_{C_i}z$，应用定理 28.3 的平方距离不等式，
$$
 \sum_i\lambda_i\|z-P_{C_i}z\|^2\le0.
$$
各权重严格正，故 $z=P_{C_i}z$ 对所有 $i$ 成立，亦即 $z$ 属于交集；反向显然。整个构造只依赖集合投影和法锥图的单调性，不需要集合指示函数可微（在边界它一般不连续可微）。

</div>

## 第二十九章

[返回本章](29_proximal_averages_envelopes_and_conjugate_duality.md)

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

**29.1** 两个二次函数的系数分别为一和三。由例 29.4 的公式，
$$
 a_{\mathrm{eff}}=\left(\frac12\cdot\frac12+\frac12\cdot\frac14\right)^{-1}-1=\frac53 .
$$
故 $p_1(x)=5x^2/6$，其近端映射为 $x/(1+5/3)=3x/8$。直接函数平均等于 $x^2$，其近端映射为 $x/(1+2)=x/3$，所以直接函数平均并不保持近端映射的平均。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

**29.2** 两个单点的重心为一、加权方差为一。由例 29.5，
$$
 p_1(x)=\delta_{\{1\}}(x)+\frac12,\quad
 e_1p_1(x)=\frac12+\frac{(x-1)^2}{2},\quad
 \operatorname{prox}_{p_1}(x)=1.
$$
两个原 Moreau 包络分别为 $x^2/2$ 与 $(x-2)^2/2$，其平均为
$$
 \frac{x^2+(x-2)^2}{4}=\frac12+\frac{(x-1)^2}{2},
$$
恰等于平均函数的包络。指示函数的加法常数不影响最近点，但包络会精确记录它。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

**29.3** $p_1$ 只在一点一具有有限值 $1/2$，其共轭直接为 $p_1^*(y)=y-1/2$。两个原指示函数的共轭分别为 $g_1(y)=0$ 与 $g_2(y)=2y$。用 (29.1)，令 $y_1=y+h,y_2=y-h$ 保持等权重心，
$$
 p_1(g_1,g_2)(y)=\inf_h\left(y-h+\frac{h^2}{2}\right)=y-\frac12.
$$
最小值在 $h=1$ 达到，确实与共轭完全相等。若忽略方差惩罚的极小值所得常数，只保留线性项 $y$，就会给出相同近端映射但错误的函数。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

**29.4** 若所有函数均为 $f$，由凸性，任意摆在重心约束上的候选满足 $\sum_i\lambda_i f(x_i)\ge f(x)$，而二次罚项非负。取全部 $x_i=x$ 足以达到 $f(x)$，故 $p_\gamma=f$，包含 $f(x)=+\infty$ 的情况。若各输入分别加上常数 $c_i$，变分表达式的目标对所有候选统一增加 $\sum_i\lambda_i c_i$，因此近端平均也恰增加此常数，近端映射不变。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

**29.5** 对平移后的函数令 $z=y+a_i$，
$$
 \operatorname{prox}_{\gamma f_i}(x)
 =a_i+\arg\min_y[f(y)+q_\gamma(y-(x-a_i))]
 =a_i+\operatorname{prox}_{\gamma f}(x-a_i).
$$
由平均公式，
$$
 \operatorname{prox}_{\gamma p_\gamma}(x)=
 \sum_i\lambda_i a_i+
 \sum_i\lambda_i\operatorname{prox}_{\gamma f}(x-a_i).
$$
若 $f=\delta_{\{0\}}$，原近端映射恒为零，于是平均近端映射恒为 $\sum_i\lambda_i a_i$，与单点指示函数的重心公式一致。

</div>

## 第三十章

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

**30.1** 有 $h(0)=h'(0)=0$，$h(1)=3/4$，$h'(1)=2$。所以
$$
 D_h(1,0)=3/4,\qquad D_h(0,1)=-3/4+2=5/4 .
$$
两者均为正但不相等。因此 Bregman 距离一般不具备通常距离的对称性质。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

**30.2** 因为 $h(2)=6$，按定义有
$$
 D_h(2,0)=6,\quad D_h(2,1)=6-3/4-2=13/4,\quad
 D_h(1,0)=3/4.
$$
所以三点恒等式左侧为 $6-13/4-3/4=2$。右侧为 $(h'(1)-h'(0))(2-1)=2$。二者完全相等。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

**30.3** 由于梯度分别为 $Mu$ 与 $Bu$，广义预解式化为
$$
 Mx-My=\gamma By\quad\Longleftrightarrow\quad
 (M+\gamma B)y=Mx .
$$
矩阵 $M+\gamma B$ 对称正定：任取非零向量，它在 $M$ 上有严格正的二次型，在 $\gamma B$ 上有非负二次型，因此可逆。所求映射为 $y=(M+\gamma B)^{-1}Mx$。当 $M=I$ 时即普通二次近端映射。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

**30.4** 上界为 $L/m=5/2$。这一上界不保证欧氏非扩张性；实际上可以构造反例。取欧氏范数，$h(u)=u^TMu/2$，$M=\operatorname{diag}(2,5)$，以及单调线性关系
$$
 A=\begin{bmatrix}0&-1\\1&0\end{bmatrix}.
$$
因 $A$ 反对称，对任意 $v$ 都有 $v^TAv=0$，故单调性成立。取 $\gamma=1$，得到
$$
 J_A^h=(M+A)^{-1}M=\frac1{11}
 \begin{bmatrix}10&5\\-2&10\end{bmatrix}.
$$
将单位向量 $e_2$ 映成 $(5,10)^T/11$，范数为 $\sqrt{125}/11>1$。又 $J_A^h(0)=0$，因此这个广义预解确实不是欧氏非扩张映射。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

**30.5** 由定理 30.5 证明中的望远镜和，且强凸常数为二，
$$
 \sum_{k=0}^{N-1}\|x_{k+1}-x_k\|^2
 \le\sum_{k=0}^{N-1}D_h(x_{k+1},x_k)\le9 .
$$
至少一个平方步差不超过平均值 $9/N$，故最小步差范数至多为 $3/\sqrt N$。该结论并不要求所有前 $N$ 步都具有如此小的步差。

</div>

## 第三十一章

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

**31.1** 因为 $D_h(u,x)=(u-x)^2/2$，且 $\nabla h$ 为恒等映射，无约束最优条件为 $x_{k+1}-x_k+\eta_k g_k=0$，即普通次梯度步
$$
 x_{k+1}=x_k-\eta_k g_k .
$$
三点不等式化为
$$
 \eta_k g_k(x_{k+1}-z)
 \le\tfrac12(z-x_k)^2-\tfrac12(z-x_{k+1})^2
      -\tfrac12(x_{k+1}-x_k)^2.
$$
此时实际上取等号，因为无约束的方向最优条件是等式。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

**31.2** 按常步长公式代入，有
$$
 \eta=\frac{\sqrt{2\cdot2\cdot8}}{4\sqrt{100}}
 =\frac{\sqrt2}{10}.
$$
相应平均误差上界为
$$
 G\sqrt{\frac{2D_h(z,x_0)}{mN}}
 =4\sqrt{\frac{16}{200}}=\frac{4\sqrt2}{5}.
$$
注意平均点按照定理 31.2 使用的是各次迭代起点 $x_0,\ldots,x_{N-1}$，而非最后点。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

**31.3** 因 $f=3h$，它的一阶线性化误差严格等于三倍的 $D_h$，所以可同时取 $L=\mu=3$。事实上对不同点 $D_h>0$，因此最小相对光滑常数和最大相对强凸常数都为三。无约束更新为
$$
 h'(y)=h'(x)-\tfrac13 f'(x)=h'(x)-h'(x)=0.
$$
因 $h'(y)=y+y^3$ 在实线上仅在零点为零，唯一更新是 $y=0$，它也是 $f$ 的唯一极小点。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

**31.4** 因 $1-\eta\mu=4/5$，推论 31.4 给出
$$
 D_h(z,x_N)\le10(4/5)^N .
$$
再用 $2/m=1$ 可得 $\|x_N-z\|^2\le10(4/5)^N$，即范数误差至多 $\sqrt{10}(4/5)^{N/2}$。这里相对强凸控制的是 Bregman 距离，而平方范数保证来自参照函数的普通强凸性。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

**31.5** 未归一化权重为 $(1/2,(1/2)e^{-\log2})=(1/2,1/4)$，故 $Z=3/4$，更新 $y=(2/3,1/3)$。由等价熵目标公式，最小目标值为
$$
 -\log Z=\log(4/3).
$$
也可以直接代入：线性项为 $(\log2)/3$，熵项为 $\tfrac23\log(4/3)+\tfrac13\log(2/3)$，总和恰为 $\log(4/3)$。

</div>

## 第三十二章

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

**32.1 解。** 对 $z_*\in[0,1]$，变分不等式为 $(z_*+1)(z-z_*)\ge0$ 对一切 $z\in[0,1]$ 成立。因 $z_*+1>0$，取 $z=0$ 即得 $z_*\le0$，而 $z_*\in[0,1]$，故只能为零。代入 $z_*=0$ 确实满足任意 $z\ge0$ 的不等式，且 $F(0)=1\ne0$。

投影为 $P_{[0,1]}(w)=\min(1,\max(0,w))$。当 $x=1,\gamma=1/2$，
$$
 y=P_{[0,1]}(1-\tfrac12(2))=0,\qquad
 x^+=P_{[0,1]}(1-\tfrac12(1))=\tfrac12.
$$
注意 $y$ 恰为解点，却不代表此次正式更新必须等于解点；第二步仍从旧点 $x$ 出发。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

**32.2 解。** 旋转 $J$ 的 Lipschitz 常数为一，又 $C$ 是全空间，投影为恒等。试探与正式更新依次为
$$
 y=x-\tfrac12Jx=(1,-1/2),\qquad
 x^+=x-\tfrac12 Jy=(3/4,-1/2).
$$
所以平方范数为 $(3/4)^2+(1/2)^2=13/16$。与原点解比较，左侧内积 $2\gamma\langle Jy,y\rangle=0$。两个步差平方分别为 $\|x-y\|^2=1/4$ 与 $\|y-x^+\|^2=1/16$，所以 (32.4) 的右侧为
$$
 1-\frac{13}{16}-\frac12\left(\frac14+\frac1{16}\right)
 =\frac1{32}\ge0 .
$$
这核对了该下降界；实际距离平方下降 $3/16$ 略大于被保证的 $5/32$，故这里估计并未恰好取等。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

**32.3 解。** 因 $x_0\in C$ 且 $\operatorname{diam}(C)\le3$，有 $\sup_{z\in C}\|x_0-z\|^2\le9$。取 $\gamma=1/4$，满足 $0<\gamma\le1/L=1/2$。由 (32.8)，当 $N=200$，
$$
       G_{\mathrm M}(\bar y_{200})
          \le\frac9{2(1/4)(200)}
          =\frac9{100}.
$$
此处 $\bar y_{200}$ 是前两百个试探点的平均，而不是末次正式更新点。这是定理目前给出精确含义的有限步保证。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

**32.4 解。** 强单调常数 $\mu=1$、Lipschitz 常数 $L=2$、步长 $\gamma=1/4$，所以
$$
 a=1-\gamma L=\tfrac12,\qquad
 b=2\gamma\mu=\tfrac12,\qquad
 \frac{ab}{a+b}=\tfrac14.
$$
由 (32.9)，$\|x^+-z_*\|^2\le(3/4)\|x-z_*\|^2$。迭代 $k$ 次得到 $\|x_k-z_*\|^2\le(3/4)^k\|x_0-z_*\|^2$；对两侧非负数开平方即
$$
             \|x_k-z_*\|\le(\sqrt3/2)^k\|x_0-z_*\|.
$$
这是由给定两个算子常数统一推导的收缩上界，并非每个满足条件的算子都达到该因子。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

**32.5 解。** 若 $u$ 是变分不等式解，则 $\langle F(u),z-u\rangle\ge0$ 对所有 $z\in C$ 成立。单调性给
$$
 \langle F(z),z-u\rangle\ge\langle F(u),z-u\rangle\ge0,
$$
所以每项 $\langle F(z),u-z\rangle\le0$，并且取 $z=u$ 可达零，故 $G_{\mathrm M}(u)=0$。

反过来，若 Minty 间隙为零，则任意测试点 $z$ 均有 $\langle F(z),u-z\rangle\le0$。给任意 $v\in C$，由凸性，$z_t=u+t(v-u)\in C$ 对 $0<t\le1$ 成立。代入 Minty 不等式得到
$$
 -t\langle F(z_t),v-u\rangle\le0
 \quad\Longrightarrow\quad
       \langle F(z_t),v-u\rangle\ge0.
$$
令 $t\downarrow0$，由 $F$ 连续及 $z_t\to u$ 得 $\langle F(u),v-u\rangle\ge0$。因 $v$ 任意，$u$ 是 (32.1) 的解。这一步使用了可行线段的存在性和场的连续性。

</div>

## 第三十三章

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

**33.1 解。** 对 $h(x)=\|x\|_2^2/2$，Bregman 距离为 $D_h(u,x)=\|u-x\|_2^2/2$。将近端目标配平方，
$$
 \gamma\langle\xi,u\rangle+\tfrac12\|u-x\|_2^2
   =\tfrac12\|u-(x-\gamma\xi)\|_2^2
      +\gamma\langle\xi,x\rangle-\tfrac{\gamma^2}2\|\xi\|_2^2 .
$$
最后两项与优化变量 $u$ 无关，所以 (33.2) 的极小点是 $P_C(x-\gamma\xi)$。于是镜像外梯度的两次近端式 (33.4) 恰成为 $y=P_C(x-\gamma F(x))$ 与 $x^+=P_C(x-\gamma F(y))$，和 (32.3) 完全相同。正是因为第二次仍使用旧基准 $x$，此对应才能成立。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

**33.2 解。** 有 $H^{-1/2}=\operatorname{diag}(1/2,1)$、$M=\operatorname{diag}(8,2)$，因此
$$
 H^{-1/2}MH^{-1/2}
       =\operatorname{diag}(2,2),\qquad L_H=2 .
$$
由命题33.1 可取 $L_{\mathrm r}=2$，定理33.2 的一步不等式允许 $0<\gamma\le1/2$。普通 Euclid 范数下，$L=\|M\|_2=8$，相同 Lipschitz 型条件只直接保证 $0<\gamma\le1/8$。新的度量对不同方向作了尺度调整；还要注意它同时改变 $D_h(z,x_0)$ 的大小，不能仅凭允许步长增大就断言完整误差界更小。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

**33.3 解。** $\varphi(u,v)=uv$ 对应 $F(u,v)=(v,-u)$，是等距旋转的线性算子，Euclid Lipschitz 常数为一且单调。起点 $x_0=(1,0)$，故
$$
 \Omega_h=\max_{(s,t)\in[-1,1]^2}
              \frac{(s-1)^2+t^2}{2}
          =\frac{4+1}{2}=\frac52 .
$$
步长 $1/2\le1/L=1$，因此推论33.4 给上界 $\Omega_h/(\gamma N)=5/N$。另一方面，
$$
 \max_{t\in[-1,1]}\bar u_Nt=|\bar u_N|,\qquad
 \min_{s\in[-1,1]}s\bar v_N=-|\bar v_N|.
$$
所以真实鞍点间隙正为 $|\bar u_N|+|\bar v_N|$，从而它不超过 $5/N$。这一界作用在平均试探点，是该有限二维鞍点问题的明确函数值保证。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

**33.4 解。** 已知 $L_{\mathrm r}=3$、$\gamma=1/6\le1/3$，所以 (33.6) 的余量系数 $1-\gamma L_{\mathrm r}=1-3/6=1/2$。对两项 $D_h(y,x)$ 和 $D_h(x^+,y)$ 均保留了负的二分之一倍。由 (33.8)，
$$
        G_{\mathrm M}(\bar y_{300})
          \le\frac2{(1/6)\cdot300}
          =\frac1{25}.
$$
这一步的平均间隙估计可以丢弃非正余量项，但其正系数在研究迭代点的相对位移时是有额外价值的。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

**33.5 解。** 一步不等式的左侧正是 $\gamma\langle F(y_k),y_k-z\rangle$。单调性可把场读数改到同一个固定测试点 $z$，
$$
     \gamma\langle F(z),y_k-z\rangle
       \le\gamma\langle F(y_k),y_k-z\rangle.
$$
将其用 $D_h(z,x_k)-D_h(z,x_{k+1})$ 估计、求和产生望远镜消去：
$$
 \gamma\left\langle F(z),\sum_{k=0}^{N-1}(y_k-z)\right\rangle
        \le D_h(z,x_0)-D_h(z,x_N)\le\Omega_h.
$$
除以 $\gamma N$ 就得到 $G_{\mathrm M}(\bar y_N)\le\Omega_h/(\gamma N)$。左侧累加的是各试探点相对测试点的位移，而非正式更新点 $x_N$ 的位移，无法仅凭恒等式替换成最后点的间隙。若需要最后点的同样速率，必须另行建立如直接残差控制、强单调收缩或其它最后点估计，不能从这个平均间隙证书直接宣称。

</div>

## 第三十四章

[回到本章习题](34_randomized_block_averaged_operators_and_weighted_fejer.md#习题)

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

**34.1** 第二块抽到时点不变，第一块首次抽到时把 $x_1$ 改成零，且以后始终为零。若 $N$ 为第一次成功的步数（从一步算起），固定条件概率使 $\mathbb P(N>k)=(1-p)^k$。因此 $\mathbb E N=\sum_{k\ge0}\mathbb P(N>k)=1/p$。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

**34.2** 投影为 $(3/2,3/2)$。更新第一块得 $(3/2,2)$，平方距离为 $25/4$；更新第二块得 $(1,3/2)$，平方距离为 $13/4$。原距离平方为五，故第一种更新反而变远，而等概率下的新距离平方均值为 $19/4<5$。这与加权条件下降一致，因为两概率相同时 $\|\cdot\|_p^2$ 只是普通平方范数的统一倍数二。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

**34.3** $T=(I+U)/2$ 取 $U=-I$ 即为零映射。$\lambda=2$ 时 $x^{k+1}=x^k+2(0-x^k)=-x^k$。从非零点出发，在两个相反点间来回振荡，残差不趋零。此时 $\lambda=1/\alpha$，而 (34.3) 的 $\gamma$ 为零，正好失去严格耗散。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

**34.4** 条件在当前点，普通平方范数的条件期望改变量为
$$
 \sum_i p_i\left[2\lambda\langle x_i-z_i,r_i(x)\rangle+
                            \lambda^2\|r_i(x)\|^2\right].
$$
而 (34.1) 比较的是不带 $p_i$ 的总交叉项与不加权残差范数，不控制任意重新给块配权之后的交叉项。加权度量正是为了逐项约去这些概率，不是在声称任一个具体块更新都下降。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

**34.5** 前 $K$ 项的期望和不超过 $\|x^0-z\|_p^2/\gamma$，故 $\min_{0\le k<K}\mathbb E\|r(x^k)\|^2$ 至多为 $\|x^0-z\|_p^2/(\gamma K)$；若先在轨道内取最小值再求期望，因最小值不大于平均，也有同一上界。独立均匀选出的指标对各期望正好做算术平均，因此也满足该界。

</div>

## 第三十五章

[回到本章习题](35_random_block_error_bounds_and_sampling_rate_balance.md#习题)

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

**35.1** 完全配方得 $\gamma=1/(4\alpha^2)-(\lambda-1/(2\alpha))^2$。所以最大值为 $1/(4\alpha^2)$，由区间内部的 $\lambda=1/(2\alpha)$ 取得。这个最优只针对公式中的通用下降常数。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

**35.2** $\chi_1=1$、$\chi_2=3/4$，取概率与 $1,4/3$ 成正比，得 $(3/7,4/7)$。此时两乘积 $p_i\chi_i$ 都是 $3/7$，故均方因子为 $4/7$。等概率时分别为 $1-1/2=1/2$ 与 $1-3/8=5/8$，较慢的因子 $5/8$ 大于 $4/7$，说明增加第二块的抽样比例有利。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

**35.3** 记 $d_0=d_p(x^0,S)$、$q=1-\theta$。Markov 不等式给
$$
 \mathbb P(d_p(x^k,S)\ge\varepsilon)\le q^k d_0^2/\varepsilon^2.
$$
若 $0<q<1$ 且 $d_0>0$，使该界至多 $\zeta$ 的一个选择是
$$
 k\ge \max\left\{0,\left\lceil
       \frac{\log[d_0^2/(\zeta\varepsilon^2)]}{-\log q}
       \right\rceil\right\}.
$$
若 $d_0=0$，起点固定，所有步都无误差；若 $q=0$，一步后距离平方期望即为零，此后距离几乎处处为零。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

**35.4** $T=(I+U)/2$，其中 $U=\operatorname{diag}(1/2,0)$ 是非扩张。$S=\{0\}$，残差各坐标为 $-x_1/4,-x_2/2$，故 $\|r(x)\|\ge\|x\|/4$，且沿第一坐标取等，最小 $\kappa=4$。取 $\lambda=1$ 给 $\gamma=1$，$p_{\min}=1/2$，所以 $\theta=1/32$、均方因子至多 $31/32$。实际独立块可由 (35.3) 算出更强速度；这里核对的是通用误差界。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

**35.5** 若第一块概率为 $p$，固定点集为 $\{(0,x_2):x_2\in\mathbb R\}$，加权距离平方为 $x_1^2/p$。第一块一旦被抽到，该距离变零；否则仍保持原值，故其期望是 $(1-p)^k(x_1^0)^2/p$。第二坐标的残差总为零，始终保持初始值；这与收敛到固定点集完全相符。

</div>


## 第三十六章

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

$y_k-z=(x_k-z)+\alpha\Delta_k$，平方展开给 $a_k+2\alpha\langle x_k-z,\Delta_k\rangle+\alpha^2\|\Delta_k\|^2$。又 $\|x_{k-1}-z\|^2=\|(x_k-z)-\Delta_k\|^2=a_k-2\langle x_k-z,\Delta_k\rangle+\|\Delta_k\|^2$，所以 $2\langle x_k-z,\Delta_k\rangle=a_k-a_{k-1}+\|\Delta_k\|^2$。代回即为 $(1+\alpha)a_k-\alpha a_{k-1}+\alpha(1+\alpha)\|\Delta_k\|^2$。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

$\alpha=0$ 时 $\mathcal E_k(z)=\|x_k-z\|^2$，迭代为 $x_{k+1}=Tx_k$（若 $T$ 是预解就是普通近端点）。(36.8) 简化为
$$
 \|x_{k+1}-z\|^2+\|x_{k+1}-x_k\|^2\le\|x_k-z\|^2 ,
$$
而 (36.11) 简化为 $\min_{0\le k<N}\|x_k-x_{k+1}\|\le\|x_0-z\|/\sqrt N$，即标准牢固非扩张的 Fejér 位移预算。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

$\alpha=1/4$ 时 $(1-\alpha)/(1-3\alpha)=(3/4)/(1/4)=3$，故总相邻位移平方和不超过 $3\cdot4=12$。再由 (36.11)，最佳残差不超过 $(1+\alpha)\sqrt{12/N}=(5/2)\sqrt{3/N}$。这是一条对前 $N$ 次中至少一个点的严格证书，不保证最后一点恰达到相同值。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

$0\in A(z)$，且 $\eta_{k+1}/\gamma\in A(x_{k+1})$。强单调性给
$$
 \mu\|x_{k+1}-z\|^2\le
     \langle\eta_{k+1}/\gamma,x_{k+1}-z\rangle
 \le \|\eta_{k+1}\|\|x_{k+1}-z\|/\gamma.
$$
若距离为零结论直接成立；否则除以距离即得上界。这个将算子图残差转成解距离的结论真正使用了 $\mu>0$，普通单调性不足以给同样的系数。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

(36.8) 累加并用 $\mathcal E_k\ge0$，得到
$$
 \sum_{k\ge0}\|\Delta_{k+1}\|^2
      \le \mathcal E_0(z)/(1-3\alpha).
$$
平方可和并不推出位移本身绝对可和，不能只从这个界推出 Cauchy 性。例如标量数列 $x_k=\sum_{j=1}^k1/j$ 的增量平方和为 $\sum 1/j^2<\infty$，但 $x_k$ 发散。即便要求有界，也可取 $x_k=\sin(\log(k+1))$，其增量绝对值至多 $\log(k+2)-\log(k+1)\le1/(k+1)$，而数列在不同趋无穷的整数子列上接近一和负一，故不收敛。因此本章使用固定点闭合性与能量距离极限的额外论证。

</div>

## 第三十七章

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

最小化 $\lambda x^2/2+(x-y)^2/(2\gamma)$ 的一阶条件给 $(1+\gamma\lambda)x=y$，故 $T(y)=y/(1+\gamma\lambda)$、$q=1/(1+\gamma\lambda)$。最优点零，$\alpha=0$ 时 $x_{k+1}=q x_k$，因此 $x_k=q^kx_0$，非零初值的精确渐近根率为 $q$。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

$s=\sqrt{1-3/4}=1/2$，故 $\alpha_*=(1/2)/(3/2)=1/3$、$r_*=1/2$。最慢特征方程为
$$
 \xi^2-(3/4)(4/3)\xi+(3/4)(1/3)=\xi^2-\xi+1/4=(\xi-1/2)^2.
$$
不加惯性的最慢根模是 $3/4$，而在该参数下变为 $1/2$。这里即使 $\alpha_*=1/3$ 不满足上一章严格小于 $1/3$ 的充分条件，也能通过精确二次谱验证。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

$r=1/2,\alpha=1/3$ 时，特征方程 $\xi^2-(2/3)\xi+1/6=0$ 的判别式 $4/9-2/3=-2/9<0$。两根互为共轭，模为 $\sqrt{1/6}<1/2=r_*$。这一方向仍比最慢方向衰减更快，虽然它的误差可能振荡。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

第一步 $a_1=q[(1+\alpha_*)-\alpha_*]=q$，而重根通解为 $(c_1+c_2k)r_*^k$。由 $a_0=1$ 得 $c_1=1$，由 $a_1=q$ 得 $c_2=q/r_*-1=s=\sqrt{1-q}>0$。因此
$$
 a_k=(1+sk)r_*^k .
$$
除以 $r_*^k$ 后为 $1+sk$，趋于无穷，证明对这种初值不可能存在统一常数 $C$ 使 $|a_k|\le C r_*^k$。其实渐近根率仍为 $r_*$，因为多项式因子的 $k$ 次方根趋于一。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

$s=\sqrt{0.1}\approx0.31623$，$\alpha_*=(1-s)/(1+s)\approx0.51949$。一般比较条件要求 $0.9(1+2\alpha)<1$，即 $\alpha<1/18\approx0.05556$，显然不允许该参数。但这个条件来自对真实二步误差使用三角不等式，忽略了相减的两项之间可能的相消；对称二次模型有精确标量递推，定理37.2给真正的渐近谱半径 $1-\sqrt{0.1}<1$，因此确实稳定。比较条件的失败只是该保守证明不能认证，而非实际不稳定的证据。

</div>


## 第三十八章

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

$x_{k+1}=(1-\alpha)x_k+\alpha(-x_k)=(1-2\alpha)x_k$，故 $x_k=(1-2\alpha)^k x_0$，残差 $r_k=2|1-2\alpha|^k|x_0|$。当 $0<\alpha<1$ 时 $|1-2\alpha|<1$，趋于零；$\alpha=0$ 时原地不动，$\alpha=1$ 时正负值交替，非零初始点不收敛。$\alpha=1/2$ 时一次迭代到零。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

$S_n=(n+1)/4$，所以
$$
 r_n\le\frac{2\operatorname{dist}(x_0,F)}{\sqrt{n+1}}.
$$
这是适用于任意该类映射、任意初值的统一非渐近上界。对于固定映射和固定初值，命题38.4还给 $\sqrt n\,r_n\to0$（平方残差可和且单调），也就是这一固定序列的实际渐近系数趋零；但没有得到对全类一致的更小幂次。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

每项 $\alpha_k(1-\alpha_k)=(k+1)/(k+2)^2\ge1/[2(k+2)]$，故和发散。由积分比较，
$$
 S_n\ge\frac12\sum_{k=0}^n\frac1{k+2}
       \ge\frac12\log\frac{n+3}{2}.
$$
所以
$r_n\le\sqrt{2/\log((n+3)/2)}\operatorname{dist}(x_0,F)$。
该上界趋零，从而满足弱收敛定理；其速度估计比固定中间松弛参数更慢。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

直接迭代时 $x_k=R_{\pi/2}^k x_0$，范数始终 $\|x_0\|>0$，残差为 $\|x_k-R_{\pi/2}x_k\|=\sqrt2\|x_0\|$（位移正交的两项平方相加）。序列以四个不同点周期重复，没有唯一聚点，而唯一不动点为零。此时 $\sum \alpha_k(1-\alpha_k)=0$，无有效平方下降，从而定理38.6的条件不成立。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

把 $S=(I+T)/2$ 代入超松弛，得到 $\alpha=\lambda/2=3/4$，仍在 $(0,1)$ 内，且 $\alpha(1-\alpha)=3/16$ 每步相同，和发散。又 $\|x-Sx\|=r(x)/2$，故
$$
 \|x_n-Sx_n\|\le
 \frac12\frac{\operatorname{dist}(x_0,F)}{\sqrt{(n+1)3/16}}
 =\frac{2\,\operatorname{dist}(x_0,F)}{\sqrt{3(n+1)}} .
$$
这里 $F=\operatorname{Fix}T=\operatorname{Fix}S$；虽然原来的 $\lambda$ 超过一，有效凸组合系数未超过一，因此定理仍适用。

</div>

## 第三十九章

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

$r(x)=\|x-P_Fx\|=\operatorname{dist}(x,F)$ 按投影定义成立，故 $\kappa=1$。若 $F$ 是闭线性子空间，将 $x_0=p+u$ 分解为 $p=P_Fx_0$ 和 $u\in F^\perp$，则 $x_k=p+(1-\alpha)^ku$，所以 $d_k=(1-\alpha)^kd_0$。通用界取 $\gamma=\alpha(1-\alpha)$ 得 $q^2=1-\alpha(1-\alpha)$；而精确因子平方 $(1-\alpha)^2$ 比该界小 $\alpha>0$，说明通用界可保守。直接使用投影的额外正交性则更锋利。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

对指定不动点 $p$，(38.2) 给 $\|x_k-p\|\le\|x_0-p\|$。若初值在闭球内，则全部轨道仍在该闭球，局部误差界每一步都适用。固定 $\alpha=1/2$ 时 $\gamma=1/4$，取允许增大的 $\kappa\ge1$，有 $q=\sqrt{1-1/(4\kappa^2)}$。因此定理39.1–39.2均可在该局部球内使用。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

$2\sin(\theta/2)=2\sin(\pi/6)=1$，故 $r(x)=\|x\|$，最佳误差界常数 $\kappa=1$。$\alpha=1/2$ 下复数步因子模为 $\cos(\pi/6)=\sqrt3/2$，因此 $r_n/\|x_0\|=(\sqrt3/2)^n$。在该旋转例中，(39.3) 的距离因子也取同一数，因为 $\gamma=1/4,\kappa=1$，所以距离估计恰好取等号。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

对 $x\ne0$，$T'(x)=1/(1+|x|)^2$，在零处导数也为一，故由中值定理非扩张。若 $T(x)=x$，非零 $x$ 可约去给 $1/(1+|x|)=1$，矛盾；所以 $F=\{0\}$。对 $x>0$ 有 $r(x)=x^2/(1+x)$，而距 $F$ 是 $x$，比值 $(1+x)/x$ 在零右侧发散，不存在局部有限误差界。

当 $\alpha=1/2$ 时
$$
 x_{k+1}=x_k-\frac{x_k^2}{2(1+x_k)}
         =x_k\frac{2+x_k}{2(1+x_k)} .
$$
正初值使所有迭代严格正且下降，极限 $L\ge0$ 由递推连续性满足 $L^2/[2(1+L)]=0$，所以 $L=0$。再计算
$$
 \frac1{x_{k+1}}-\frac1{x_k}=\frac1{2+x_k}\to\frac12.
$$
求和并除以 $k$，由 Cesàro 平均得 $(1/x_k)/k\to1/2$，故 $k x_k\to2$。这个例子的距离按倒数下降而非几何下降，与缺少局部误差界相符。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

对固定非零旋转，$\sigma_\theta=|\cos(\theta/2)|<1$，所以 $r_n=2|\sin(\theta/2)|\sigma_\theta^n\|x_0\|$ 的几何衰减压过 $\sqrt n$ 的增长，乘积趋零（若 $\sigma=0$ 则一步后为零）。达到 (39.7) 的角度可取 $\theta_n=2\arcsin(1/\sqrt{n+1})$，它随 $n$ 趋零。对该逐步选取的映射族和单位初值，$\sqrt n r_n\to2e^{-1/2}>0$。故固定每个 $\theta$ 后取 $n$ 极限与先取所有 $\theta$ 上的最坏值不是同一个结论，一致的小 $o$ 不成立。

</div>


## 第四十章习题解答

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

$Tx-Ty=c(x-y)$，残差差值为 $(1-c)(x-y)$，故 (40.2) 对任意非零差向量等价于

$$
 c^2\le1-\frac{1-\alpha}{\alpha}(1-c)^2.
$$

因为 $1-c>0$，整理为 $2(1-c)\ge(1-c)^2/\alpha$，即 $\alpha\ge(1-c)/2$。该值位于 $(0,1)$ 中且使不等式取等，故为最小参数。$c=0$ 时为 $1/2$，与投影到 $\{0\}$ 坚定非扩张一致。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

三个比值 $\alpha_i/(1-\alpha_i)$ 分别为 $1,1/2,2$，故 $\xi=7/2$，由 (40.4) 可取复合平均参数 $(7/2)/(9/2)=7/9$。等权平均参数为 $(1/2+1/3+2/3)/3=1/2$。两种参数分别表达顺序复合与并行平均的保证界。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

坚定非扩张给 $\alpha_1=\alpha_2=1/2$，所以 $\xi=1+1=2$，代入 (40.6) 得 $r_k=\|x_k-T_2T_1x_k\|\le\sqrt{2/(k+1)}d(x_0,F)$。此处 $r_k$ 是整轮初点和末点之差的范数，两个内部向量差可能相互抵消，所以不能把该数值直接当作每一项 $\|x_k-T_1x_k\|$ 或 $\|T_1x_k-T_2T_1x_k\|$ 的独立界。内部平方和的控制应使用 (40.7)。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

任意常值映射 $T$ 的两输出之差为零，(40.2) 在 $\alpha=1/2$ 时成为 $0\le\|x-y\|^2-\|x-y\|^2=0$，故两个映射坚定非扩张。各自固定集为 $\{0\},\{1\}$，交集为空。$T_2T_1$ 恒等于一的常值映射，其固定集是 $\{1\}$；等权平均 $S=(T_1+T_2)/2$ 恒等于 $1/2$ 的常值映射，固定集是 $\{1/2\}$。定理40.4 要求共同固定集非空，此例不满足假设，故不是反例。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

设 $T=(1-\alpha)I+\alpha N$，$N$ 非扩张，则

$$
 S_\lambda=(1-\lambda)I+\lambda[(1-\alpha)I+\alpha N]
           =(1-\lambda\alpha)I+\lambda\alpha N .
$$

因 $0<\lambda\alpha<1$，这正是平均参数 $\lambda\alpha$ 的表示。$S_\lambda x=x$ 当且仅当 $\lambda(Tx-x)=0$，因 $\lambda>0$ 等价于 $Tx=x$。这里仅要求乘积 $\lambda\alpha$ 在 $(0,1)$，故允许 $1<\lambda<1/\alpha$。

</div>

## 第四十一章习题解答

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

交集是第一象限。设 $u_-=\max(-u,0)$、$v_-=\max(-v,0)$，则 $d(x,C_1)=u_-$、$d(x,C_2)=v_-$，而 $d(x,C)=\sqrt{u_-^2+v_-^2}$。由 $\sqrt{u_-^2+v_-^2}\le\sqrt2\max(u_-,v_-)$ 得全局正则性。取 $u=v=-a$、$a>0$，两距离均为 $a$，交集距离 $\sqrt2a$，故等号成立且为非可行点。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

$\kappa^2m=4\cdot4=16$，由 (41.7) 平方距离收缩因子为 $15/16$，距离收缩因子 $\rho_{\rm cyc}=\sqrt{15}/4$。同步等权时 $\omega_{\min}=1/4$，由 (41.9) 平方距离因子也是 $1-(1/4)/4=15/16$，所以两个理论上界相同，但实际收敛率未必相同。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

最小权重 $\omega_{\min}=1/8$，代入 (41.9) 得平方距离收缩因子 $1-(1/8)/4=31/32$。等权重的因子为 $15/16=30/32$，故此不等权分配的统一上界更弱（更接近一）。这只是由最小权重推出的保守界；特定集合中的实际迭代误差仍可能较小。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

由 (41.11) 取 $\rho=1/2$，得

$$
 \|x_k-x_\infty\|\le
 \frac{2(1/2)^k}{1-1/2}d(x_0,C)
      =4(1/2)^k d(x_0,C).
$$

当 $d(x_0,C)=1,k=10$，上界为 $4/1024=1/256$。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

两单独圆盘距离都为 $\sqrt{1+t^2}-1$，所以距离和是 $2(\sqrt{1+t^2}-1)$，而交集距离为 $|t|$。对应比值

$$
 \frac{|t|}{2(\sqrt{1+t^2}-1)}
 =\frac{\sqrt{1+t^2}+1}{2|t|}
 \longrightarrow+\infty
$$

当 $t\to0,t\ne0$，因此用距离和替代最大距离也不能让该比值有统一有限上界。这两种距离违反量只相差最多常数二，无法消除切触点附近的退化。

</div>


## 第四十二章习题解答

<div data-mb-solution="ch42-ex01-answer" data-mb-for="ch42-ex01">

每个 $x$ 都满足 $0\in Ax+Bx$，所以 $Z=H$；$u\in Ax$ 则 $u=0$，而 $-u=0\in Bx$，故 $K=\{0\}$、$\mathcal S=H\times\{0\}$。零算子的解算子与反射均为恒等映射，所以 $T=I$，不动点集为全空间，(42.5) 把 $(x,0)$ 映为 $x$。

</div>

<div data-mb-solution="ch42-ex02-answer" data-mb-for="ch42-ex02">

和为 $(x-1)+(2x+1)=3x$，原解为 $x=0$。由 $u=Ax=-1$、$Bx=1=-u$，解对为 $(0,-1)$，由 (42.5) 在 $\gamma=1$ 时唯一不动点为 $z=-1$。独立核对：$J_A(z)=(z+1)/2$，故 $J_A(-1)=0$，且 $J_B(2\cdot0-(-1))=J_B(1)=0$，确为不动点。

</div>

<div data-mb-solution="ch42-ex03-answer" data-mb-for="ch42-ex03">

不能推出，因为 (42.6) 还需对偶分量才能确定 $z$。例如 $A=B=N_{\{0\}}$，法锥在零点值为 $H$、其余为空；每个解算子恒零、反射为 $-I$，故 $T=(I+(-I)^2)/2=I$，任意两个不同 $z,w$ 均为不动点且解算子取值均零。解对在这个例子中为 $(0,u)$、$u\in H$。

</div>

<div data-mb-solution="ch42-ex04-answer" data-mb-for="ch42-ex04">

已知任意 $x\in H$ 的对应解对为 $(x,Sx)$，其不动点状态是 $(I+\gamma S)x$。由于 $S^2=-I$，
$(I+\gamma S)(I-\gamma S)=(1+\gamma^2)I$，故 $I+\gamma S$ 为双射，所有 $z\in H$ 都是不动点。对于每个 $z$，配对为
$$
 x=\frac{I-\gamma S}{1+\gamma^2}z,\qquad u=Sx .
$$

</div>

<div data-mb-solution="ch42-ex05-answer" data-mb-for="ch42-ex05">

由定理42.1，$\mathcal S$ 与 $\operatorname{Fix}T$ 之间为双射，所以单元素集合必对应单元素集合，其元素由 (42.5) 为 $x_*+\gamma u_*$。反向若不动点唯一，应用 (42.6) 也只会得到唯一解对；即两者唯一性等价。

</div>

## 第四十三章习题解答

<div data-mb-solution="ch43-ex01-answer" data-mb-for="ch43-ex01">

$(x,u),(y,v)\in\operatorname{gra}N_C$ 意味着 $x,y\in C$、$\langle u,z-x\rangle\le0$ 和 $\langle v,z-y\rangle\le0$ 对全部 $z\in C$ 成立。取 $z=y,x$ 分别代入，若 $\langle x-y,u-v\rangle=0$，两个各非负的量 $\langle u,x-y\rangle$ 与 $\langle v,y-x\rangle$ 之和为零，所以均为零。于是对于任意 $z\in C$，$\langle u,z-y\rangle=\langle u,z-x\rangle+\langle u,x-y\rangle\le0$，故 $u\in N_C y$；类似地 $v\in N_C x$，证得参数单调性。

</div>

<div data-mb-solution="ch43-ex02-answer" data-mb-for="ch43-ex02">

对 $x\in U$，$N_U(x)=U^\perp$；其余点法锥为空，因此 $Z=U$、$K=U^\perp$，每个 $(x,u)\in U\times U^\perp$ 都满足解对条件。$M=U+\gamma U^\perp=H$。取任意 $x_0\in U,u_0\in U^\perp$，有 $P_U(z-\gamma u_0)=P_Uz$、$\gamma P_{U^\perp}((z-x_0)/\gamma)=P_{U^\perp}z$，二者相加即 $z=P_Mz$。

</div>

<div data-mb-solution="ch43-ex03-answer" data-mb-for="ch43-ex03">

非空共同定义域仅零点，且 $N_{[0,\infty)}(0)=(-\infty,0]$、$N_{(-\infty,0]}(0)=[0,\infty)$，所以 $Z=\{0\}$、$K=(-\infty,0]$，解对为 $(0,u)$、$u\le0$。由 (43.3)，$M=(-\infty,0]$ 对任意 $\gamma>0$ 成立。最近不动点即 $P_Mz=\min(z,0)$；(43.4) 右侧为 $0+\gamma\min(z/\gamma,0)=\min(z,0)$。

</div>

<div data-mb-solution="ch43-ex04-answer" data-mb-for="ch43-ex04">

按 (43.5)，对候选解对的距离平方为
$\|e-(x-x_0)\|^2+\|f-\gamma(u-u_0)\|^2+\|h\|^2$。最后一项不依赖候选 $x,u$，所以增大、减小或改动 $h$ 的方向都不会改变各自的唯一最小解，也不改变最近不动点。它只改变最小距离平方中的加法常数。

</div>

<div data-mb-solution="ch43-ex05-answer" data-mb-for="ch43-ex05">

若 $Z=\{x_*\},K=\{u_*\}$，总有 $\mathcal S\subset Z\times K$。又假设至少存在一对解，故 $\mathcal S=\{(x_*,u_*)\}$。这里没有机会构造新的交叉解对，不需要参数单调性。由定理42.1，不动点唯一为 $x_*+\gamma u_*$。

</div>
