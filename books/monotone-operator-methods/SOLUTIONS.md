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
