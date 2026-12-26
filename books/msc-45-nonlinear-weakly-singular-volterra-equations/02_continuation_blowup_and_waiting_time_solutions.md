# 第二章　局部轨道何时延续，何时会分叉

反馈在有限的状态范围内可能有明确的 Lipschitz 常数，但状态越大，常数也越大。可以先把反馈的输入限制在一个大盒子内，解出这道全局 Lipschitz 方程，再追踪盒子何时第一次被碰到。把盒子逐次放大，就能辨认原方程能够解到什么时候。相反，若反馈在零点附近已经丧失 Lipschitz 性，即使轨道尚未离开任何有界范围，也可能有多种未来。

## 2.1 从每个截断盒接出一条最大解

沿用[第一章](01_fractional_kernel_and_picard_convergence.md)的 $0<\alpha<1$ 与 $I^\alpha$。设 $f:[0,\infty)\to\mathbb R$ 连续，$F:[0,\infty)\times\mathbb R\to\mathbb R$ 连续，并假定对每个有限的 $T,R>0$，存在 $L_{T,R}<\infty$ 使

$$
|F(t,x)-F(t,y)|\le L_{T,R}|x-y|\qquad
(0\le t\le T,\ |x|,|y|\le R).
$$

要求 $u(t)=f(t)+(I^\alpha F(\cdot,u))(t)$，包括 $u(0)=f(0)$。到达较晚的时刻仍使用从零开始的全部历史。

**定理 2.1（最大解与有界延拓）。** 在上述假设下，存在 $T_*\in(0,\infty]$ 和唯一的最大连续解 $u$，定义于 $[0,T_*)$。任何其他连续解在公共区间与它相同。若 $T_*<\infty$，则 $u$ 在 $[0,T_*)$ 上无界。

**证明。** 对整数 $R>|f(0)|$，设 $c_R(x)=\min(R,\max(-R,x))$，令 $F_R(t,x)=F(t,c_R(x))$。$c_R$ 为 $1$-Lipschitz，所以在每个固定的有限时间区间，$F_R$ 关于全部 $x$ 是全局 Lipschitz。由定理 1.2，每个有限闭时间区间都有唯一的截断解。把两个取不同终点的解都限制在它们的公共区间时，积分仍只使用公共区间内的历史，因此由唯一性拼出定义在整个半轴上的 $u_R$。

令 $\tau_R$ 为 $u_R$ 第一次达到 $|u_R|=R$ 的时刻，若从未达到则取无穷。由连续性与 $|f(0)|<R$，有 $\tau_R>0$。若 $S>R$，在 $[0,\min(\tau_R,\tau_S))$，$u_R,u_S$ 都满足原方程。在任一闭子区间，两条解有界，取一个更大的共同截断半径，两者便由该截断方程的唯一性相等。若 $\tau_S<\tau_R$，连续性会使 $u_R(\tau_S)$ 与 $u_S(\tau_S)$ 相同，但前者模长小于 $R$，后者模长等于 $S$。若 $\tau_R=\tau_S<\infty$，同样因两者模长分别为 $R,S$ 得到矛盾。故 $\tau_S\ge\tau_R$，且当 $\tau_R<\infty$ 时严格大于 $\tau_R$。

取 $T_*=\sup_R\tau_R$。在任意时刻 $t<T_*$，取使 $t<\tau_R$ 的 $R$，以 $u_R(t)$ 定义 $u(t)$。前面的相等性使定义与 $R$ 无关，也保证 $u$ 在每个有限子区间连续并满足带原始历史的方程。与其他解作比较时，在任一公共的有限闭子区间内，再用大盒子的截断唯一性，得到相等。若 $T_*$ 有限，则每个 $\tau_R$ 都有限且严格小于 $T_*$。由 $u=u_R$ 在 $t<\tau_R$ 时成立，再用连续性，有 $|u(\tau_R)|=R$。因此 $u$ 无界，不能连续越过 $T_*$。若 $T_*=\infty$，已经得到整体解。$\square$

**推论 2.2（线性增长保证整体延续）。** 若另对每个有限 $T>0$ 能取 $A_T,B_T\ge0$ 使 $|F(t,x)|\le A_T+B_T|x|$ 对所有 $0\le t\le T$、$x\in\mathbb R$ 成立，则 $T_*=\infty$。

**证明。** 对任何 $t<T_*$，由第一章的正核估计，在 $[0,t]$ 上有

$$
|u|\le C_T+B_T I^\alpha |u|,\qquad
C_T=\|f\|_{C[0,T]}+\frac{A_T T^\alpha}{\Gamma(\alpha+1)}
$$

只要 $t\le T$。迭代这个不等式，如定理 1.2 的最后一段，得到 $\|u\|_{C[0,t]}\le C_T\sum_{n\ge0}B_T^nT^{n\alpha}/\Gamma(1+n\alpha)$。所得界不随 $t\le T$ 变化。如果 $T_*$ 有限，可取 $T=T_*$，得到在整个最大区间有界，与定理 2.1 矛盾。$\square$

## 2.2 超线性反馈怎样在有限时刻变得无界

令 $p>1$、$x_+=\max(x,0)$，考虑 $u=1+I^\alpha(u_+^p)$。反馈在每个有界区间 Lipschitz，故有定理 2.1 的最大解。它满足 $u\ge1$，并随 $t$ 非降。后一结论可从截断迭代得到。若 $g$ 非负且非降，将 $I^\alpha g(t)$ 写成 $\Gamma(\alpha)^{-1}\int_0^t r^{\alpha-1}g(t-r)\,dr$。当 $t$ 增加，公共区间内的 $g(t-r)$ 非降，多出的积分也非负，故结果非降。截断反馈 $(c_R(x)_+)^p$ 非降且非负，从常数 $1$ 开始的各次迭代就都非降，一致极限及各段拼接保留这个性质。

定 $t_0=0$，令

$$
t_{k+1}-t_k=\bigl(2\Gamma(\alpha+1)\bigr)^{1/\alpha}
                  2^{-k(p-1)/\alpha},\qquad k\ge0.
$$

若最大解能定义到 $t_{k+1}$，且已知 $u(t_k)\ge2^k$，则在 $[t_k,t_{k+1}]$ 有 $u(s)^p\ge2^{kp}$。只取原方程中这一段正积分，得到

$$
u(t_{k+1})\ge
1+2^{kp}\frac{(t_{k+1}-t_k)^\alpha}{\Gamma(\alpha+1)}
=1+2^{k+1}.
$$

由 $u(0)=1$ 开始归纳。如果解能定义在 $\lim_k t_k$ 之后，这一串读数会在有限时刻趋于无穷，与连续性矛盾。因此

$$
T_*\le\frac{\bigl(2\Gamma(\alpha+1)\bigr)^{1/\alpha}}
                {1-2^{-(p-1)/\alpha}}<\infty.
$$

这个上界利用了每次把状态提高一倍所需的时间形成几何级数。此例中的单调性和定理 2.1 还说明 $u(t)$ 在 $t\uparrow T_*$ 时趋于正无穷。

## 2.3 从同一个零初值可以在不同时间启动

**命题 2.3（等待任意时长的解）。** 对 $0<p<1$，方程 $u=I^\alpha(u_+^p)$ 有恒零解。对每个 $a\ge0$，还存在解

$$
u_a(t)=C(t-a)_+^\beta,\qquad
\beta=\frac{\alpha}{1-p},\qquad
C=\left(\frac{\Gamma(p\beta+1)}{\Gamma(\beta+1)}\right)^{1/(1-p)} .
$$

**证明。** 当 $t\le a$，两侧均为零。当 $t>a$，右侧只有 $s>a$ 的部分有贡献。令 $s=a+r$，再用命题 1.1 的幂函数公式，得到

$$
I^\alpha(u_a^p)(t)
=C^p\frac{\Gamma(p\beta+1)}{\Gamma(p\beta+\alpha+1)}
 (t-a)^{p\beta+\alpha}.
$$

所取的 $\beta$ 满足 $p\beta+\alpha=\beta$。所取的 $C$ 又满足 $C^{1-p}=\Gamma(p\beta+1)/\Gamma(\beta+1)$，故右端恰为 $u_a$。所有这些函数连续，且在零点取零。$\square$

不同的 $a$ 给出不同的启动时刻。这里 $x\mapsto(x_+)^p$ 在零点附近的差商 $x^{p-1}$ 没有上界，所以不符合定理 2.1 的局部 Lipschitz 假设。

## 习题

<div data-mb-exercise="weakly-singular-02-01">

**2.1** 对 $F(t,x)=x^2+\sin t$，证明截断后的 $F_R$ 在整个实轴上的 Lipschitz 常数可取 $2R$。若 $f(0)=1$，说明 $\tau_R$ 对整数 $R\ge2$ 为何严格正。

</div>

<div data-mb-exercise="weakly-singular-02-02">

**2.2** 对 $F(t,x)=x\sin(x^2)$ 与任意连续 $f$，证明最大解定义在整个半轴上，并给出任意有限时间内的一致范数界。

</div>

<div data-mb-exercise="weakly-singular-02-03">

**2.3** 对 $\alpha=p=1/2$ 的方程 $u=I^\alpha(u_+^p)$，求命题 2.3 的 $\beta,C$。直接计算卷积，验证所得解可以在任意 $a\ge0$ 后启动。

</div>

<div data-mb-exercise="weakly-singular-02-04">

**2.4** 在 $u=I^\alpha(u_+^p)$ 中暂取一般 $p>0$。如果存在形如 $C t^\beta$ 的解，且 $C,\beta>0$，从幂次匹配推出 $p<1$。再说明 $p\ge1$ 时零是唯一连续解。

</div>

<div data-mb-exercise="weakly-singular-02-05">

**2.5** 在 $u=1+I^\alpha(u_+^p)$ 中取 $\alpha=1/2$、$p=2$。算出把阈值从 $2^k$ 提到 $2^{k+1}$ 的时间上界和所得的有限最大时间上界。

</div>
