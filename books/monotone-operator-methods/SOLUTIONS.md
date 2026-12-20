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
