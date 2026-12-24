# 第二十五章　对合的不动点有多少：平方根中心与奇偶格点

在很多随机置换里，问不动点数只需看一个固定均值的 Poisson 极限。对合不一样：若标签不动，就不必与另一个标签成对，数量往往长到 $\sqrt n$，却只在 $n^{1/4}$ 的尺度上摆动。还要解释一个看似不合拍的细节：正态曲线是连续的，而任何对合的不动点数都和总标签数同奇偶。比较一整段的概率时看不出这一区别；但若问恰好等于一个可能的整数，概率的局部近似会因此多出一个因子 $2$。

## 25.1 把总数条件移到两个 Poisson 的均值上

固定 $u>0$。对每个 $n\ge1$，选上一章条件表示中的正根
$$
r=\frac{\sqrt{u^2+4n}-u}{2},\qquad
\alpha=ur,\qquad \beta=r^2/2,\qquad
\alpha+2\beta=n .
$$
这里 $r,\alpha,\beta$ 都随 $n$ 变化。相应地 $A\sim\operatorname{Pois}(\alpha)$、$B\sim\operatorname{Pois}(\beta)$ 独立。随 $n\to\infty$，$r\sim\sqrt n$，且 $\alpha$ 与 $\sqrt\beta$ 同阶。取 $W_n=\{a\in\mathbb Z_{\ge0}:|a-\alpha|\le\alpha^{2/3}\}$；它比 $A$ 的典型波动带宽 $\sqrt\alpha$ 大，但仍比 $B$ 的波动带宽 $\sqrt\beta$ 小。

**引理 25.1（Poisson 中心估计）。** 若 $X$ 的均值为 $\lambda\to\infty$ 且服从 Poisson 分布，那么对固定 $K>0$、所有满足 $|j-\lambda|\le K\sqrt\lambda$ 的整数 $j$，
$$
\sqrt{2\pi\lambda}\,\Pr(X=j)
=\exp\!\left(-\frac{(j-\lambda)^2}{2\lambda}\right)\bigl(1+O_K(\lambda^{-1/2})\bigr).
$$
此外 $\sup_j\Pr(X=j)=O(\lambda^{-1/2})$。

**证明。** 写 $s=j-\lambda$。用 $j!=\sqrt{2\pi j}(j/e)^j(1+O(j^{-1}))$ 展开 Poisson 质量的对数，在上述范围 $j/\lambda=1+O_K(\lambda^{-1/2})$，得到
$$
\log\!\bigl(\sqrt{2\pi\lambda}\Pr(X=j)\bigr)
=s-(\lambda+s)\log(1+s/\lambda)
-\tfrac12\log(1+s/\lambda)+O(j^{-1})
=-\frac{s^2}{2\lambda}+O_K(\lambda^{-1/2}).
$$
其中二次项来自 $\log(1+x)=x-x^2/2+O(x^3)$；余项中的 $|s|^3/\lambda^2$ 至多为 $O_K(\lambda^{-1/2})$。取指数得到估计。相邻非零质量之比为 $\lambda/(j+1)$，故有一处最大值在 $\lfloor\lambda\rfloor$；把这个格点代入即可得全局上界。

令 $\mathcal P_n=\{a\in\mathbb Z_{\ge0}:a\equiv n\pmod2\}$。如果 $a\in\mathcal P_n\cap W_n$，那么 $(n-a)/2$ 是非负整数（$n$ 充分大），离 $\beta$ 至多 $\alpha^{2/3}/2=o(\sqrt\beta)$。因此引理表明，在整段 $W_n$ 的正确奇偶类上，$\Pr(B=(n-a)/2)=(2\pi\beta)^{-1/2}(1+o(1))$ 一致成立。错奇偶时事件不可能发生。窗外部分利用引理的全局上界与 Chebyshev：
$$
\sum_{a\notin W_n}\Pr(A=a)\Pr(2B=n-a)
\le O(\beta^{-1/2})\Pr(A\notin W_n)
=O(\beta^{-1/2}\alpha^{-1/3}).
$$

## 25.2 奇偶筛选不改变宏观形状，却改变单点质量

**定理 25.2（奇偶局部极限与正态极限）。** 固定 $u>0$，有
$$
\Pr(A+2B=n)\sim \frac{1}{2\sqrt{2\pi\beta}}=\frac{1}{2\sqrt\pi\,r}.
$$
带权对合的 $F_n$ 与 $A$ 给定 $A\in\mathcal P_n$ 后的分布，全变差距离趋于零。对每个固定 $K>0$，当 $a\in\mathcal P_n$ 且 $|a-\alpha|\le K\sqrt\alpha$ 时，一致地
$$
\sqrt\alpha\,\Pr(F_n=a)
=2\phi\!\left(\frac{a-\alpha}{\sqrt\alpha}\right)+o(1),
\qquad
\phi(x)=\frac{e^{-x^2/2}}{\sqrt{2\pi}}.
$$
其他奇偶的点质量为零。特别地，$(F_n-\alpha)/\sqrt\alpha$ 依分布趋于标准正态，$\mathbb E F_n=\alpha+o(\sqrt\alpha)$ 且 $\operatorname{Var}(F_n)\sim\alpha$。

**证明。** Poisson 的生成函数给 $\mathbb E[(-1)^A]=e^{-2\alpha}$，故正确奇偶的质量是
$$
p_n=\Pr(A\in\mathcal P_n)=\frac{1+(-1)^n e^{-2\alpha}}2.
$$
上一节在窗内的一致估计与窗外的上界说明，$\Pr(A+2B=n)=(2\pi\beta)^{-1/2}(p_n+o(1))$，给出第一式。

上一章的条件化公式说明，$F_n$ 在窗内正确奇偶点的质量等于 $\Pr(A=a)(1+o(1))/p_n$，相对误差一致。窗外两种分布各自的总质量都趋于零：对 $A$ 的奇偶条件分布用 Chebyshev 后除以 $p_n$，对 $F_n$ 用上一节尾项除以 $\Pr(A+2B=n)$。窗内逐项相加、窗外直接用总质量控制，得全变差结论。再对 $A$ 在 $|a-\alpha|\le K\sqrt\alpha$ 使用引理，其中正确奇偶的质量在除以 $p_n$ 后翻倍，得到单点局部式。

将局部式在任意有界区间内求和。标准化的正确格点间隔为 $2/\sqrt\alpha$，恰与局部式的因子 $2$ 相抵，所得是 $\phi$ 的 Riemann 和。为将有界区间结论延伸到半无限区间，注意全体格点上有 $\Pr(F_n=a)\le C\Pr(A=a)$（$n$ 充分大）：分子的 $B$ 质量不超过 $O(\beta^{-1/2})$，分母与 $\beta^{-1/2}$ 同阶。故标准化的尾质量可用 $C/K^2$ 控制。这样得到正态极限。最后由 Poisson 生成函数 $e^{\alpha(e^t-1-t)}$ 在 $t=0$ 的四阶展开，$\mathbb E(A-\alpha)^4=3\alpha^2+\alpha$；质量界于是给标准化 $F_n$ 一致有界的四阶矩。截去大尾部后，弱收敛给前两阶矩收敛，再让截断增大，即得均值、方差结论。

例如对均匀的 $u=1$，可用 $\sqrt n$ 作中心、$n^{1/4}$ 作标准化尺度，因为 $\alpha-\sqrt n$ 有界且 $\sqrt\alpha/n^{1/4}\to1$。若只问一个不动点数的精确概率，却仍不能抹掉奇偶格点。

## 25.3 同一个条件概率还给总权渐近

**推论 25.3（对合的总权）。** 对每个固定 $u>0$，
$$
Z_n(u)\sim
\frac{n!\,e^{ur+r^2/2}}{2\sqrt\pi\,r^{n+1}}
\sim \frac{1}{\sqrt2}\,n^{n/2}\exp\!\left(-\frac n2+u\sqrt n-\frac{u^2}{4}\right).
$$

**证明。** 从第 24 章给出的条件概率恒等式解出 $Z_n$，并代入定理 25.2。要化简第一种表达，展开
$$
r=\sqrt n-\frac u2+\frac{u^2}{8\sqrt n}+O_u(n^{-3/2}),\qquad
\log r=\tfrac12\log n-\frac{u}{2\sqrt n}+O_u(n^{-3/2}).
$$
第二行中阶数 $n^{-1}$ 的项抵消。再用 $ur+r^2/2=n/2+ur/2=n/2+u\sqrt n/2-u^2/4+O_u(n^{-1/2})$，并把 Stirling 中的 $\sqrt{2\pi n}$ 除以 $2\sqrt\pi\,r$，其比值趋于 $1/\sqrt2$。其余指数合并即得第二式。

把 $u$ 直接设成零不属于这个极限：此时 $A$ 不再有分散到两种奇偶上的波动，且奇数 $n$ 根本没有对象。无权对合的经典复积分推导可对照 [Flajolet 与 Sedgewick，《Analytic Combinatorics》，第 VIII.5 节](https://ac.cs.princeton.edu/home/AC.pdf#page=572)；这里用两种 Poisson 变量的尺度分离，保留了不动点的局部信息。

## 习题

<div data-mb-exercise="ch25-ex01">

取 $u=4$，令 $a_n$ 是与 $n$ 同奇偶且最接近 $\alpha$ 的非负整数。给出 $\alpha$ 的首两项，并计算 $n^{1/4}\Pr(F_n=a_n)$ 的极限。

</div>

<div data-mb-exercise="ch25-ex02">

对固定 $u>0$，只用局部式证明 $\Pr(|F_n-\alpha|\le\sqrt\alpha)\to\int_{-1}^{1}\phi(x)\,dx$。在求和时，哪个因子抵消了局部式的 $2$？

</div>

<div data-mb-exercise="ch25-ex03">

现在把权真正设成 $u=0$（只保留无不动点的对象）。求奇偶 $n$ 下的准确总权；当偶数 $n$ 趋于无穷，求渐近并与把 $u=0$ 形式代入推论 25.3 得到的表达比较。

</div>

<div data-mb-exercise="ch25-ex04">

从推论 25.3 求 $Z_n(2)/Z_n(1)$ 的渐近。将它解释成均匀对合中一个精确的期望，说明为什么不能将该期望替换成 $2^{\mathbb E F_n}$。

</div>

<div data-mb-exercise="ch25-ex05">

不用正态极限反推尾部。先由 Poisson 的中心生成函数算出四阶中心矩，再证明当 $n$ 足够大时，对任意 $t>0$，
$$
\Pr(|F_n-\alpha|>t\sqrt\alpha)\le C_u/t^4.
$$
这里的常数不依赖于 $t,n$。

</div>

[查看本章题解](SOLUTIONS.md#第二十五章)
