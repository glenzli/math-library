# 第一百零三章 逆时钟时间变换算子半群与广义 Volterra 演化

第102章定义了逆 Bernstein 时钟分布并证明其双重 Laplace 变换。将原本按普通时间 $s$ 演化的线性算子半群按该时钟分布平均，就能得到带记忆核的演化。这种平均通常不再具有普通的半群乘法规律，但其 Laplace 变换却恰为原生成元的另一份预解算子。本章严格建立这一联系，证明强连续、Volterra 积分方程和唯一性，并在有界生成元下直接从势测度卷积幂构造绝对连续解。

## 103.1 时间变换算子族

设 $X$ 是实或复 Banach 空间，$(T(s))_{s\ge0}$ 是强连续收缩半群，即 $T(0)=I$，$T(s+r)=T(s)T(r)$，$\|T(s)\|\le1$，且对每个 $x\in X$，$T(s)x$ 关于 $s$ 连续。记其生成元为 $A$。

取非零、无界的完全 Bernstein 指数 $\psi$；以及第102章的逆时钟分布 $\eta_t$，并在 $t=0$ 定义 $\eta_0=\delta_0$。定义

$$
R_\psi(t)x=\int_{[0,\infty)}T(s)x\,\eta_t(ds).
$$

每个向量函数连续且有界，所以 Bochner 积分存在：它取值于可分轨道闭线性张成（由连续路径的有理时刻值生成），且范数可积。积分给线性有界算子 $R_\psi(t)$，$\|R_\psi(t)\|\le1$。由于 $\psi$ 无界，第102.3节给 $\eta_t\Rightarrow\delta_0$ 当 $t\downarrow0$。直接分割小时间 $s$ 和大时间尾质量，利用 $T(s)x\to x$，可证 $R_\psi(t)x\to x$。所以初值连续，而有界指数的逆时钟不同初始极限提醒我们不能删除无界条件。

下面证明任意正阈值处的强连续性。先取 $x\in D(A)$，利用标准强连续半群的生成元基本性质 $T(s)x-x=\int_0^s T(v)Ax\,dv$，并用逆时钟矩有限及 Fubini 得

$$
R_\psi(t)x=x+\int_0^\infty T(v)Ax\,\mu_v([0,t))\,dv.
$$

对 $t_2>t_1\ge0$，由 $\mu_v$ 的正性和收缩性，

$$
\|R_\psi(t_2)x-R_\psi(t_1)x\|
\le\|Ax\|\,U_0([t_1,t_2)).
$$

因为 $\psi$ 无界且完全 Bernstein，第100章证明势 $U_0$ 具有密度而无原子，区间长度趋零时右侧质量趋零，从而连续。生成元的定义域在 $X$ 稠密，且 $R_\psi(t)$ 是统一收缩，故对一般 $x$ 以定义域向量逼近也得到强连续性。

## 103.2 Laplace 变换中的算子预解

对任意 $\lambda>0$，上一章双重测度公式和 Bochner–Fubini 给

$$
\begin{aligned}
\widehat R_\psi(\lambda)x
&=\int_0^\infty e^{-\lambda t}R_\psi(t)x\,dt\\
&=\frac{\psi(\lambda)}{\lambda}
\int_0^\infty e^{-s\psi(\lambda)}T(s)x\,ds.
\end{aligned}
$$

这里绝对可积性由 $\|T(s)x\|\le\|x\|$ 和正测度总质量控制。对 $r>0$，收缩半群的标准预解公式为

$$
(rI-A)^{-1}x=\int_0^\infty e^{-rs}T(s)x\,ds .
$$

使用这一标准半群定理（其假设恰是强连续收缩半群），便有

$$
\boxed{
\widehat R_\psi(\lambda)
=\frac{\psi(\lambda)}{\lambda}(\psi(\lambda)I-A)^{-1}.
}
$$

其标量验证最直观：当 $A=-zI$、$z>0$，公式变成 $\widehat r_z(\lambda)=\psi(\lambda)/[\lambda(\psi(\lambda)+z)]$，与第101章的松弛解完全相符。

不过 $R_\psi(t)$ 通常不是普通半群。例如 $\psi(\lambda)=\lambda^\alpha$（$0<\alpha<1$）且 $A=-zI$ 时，标量解为第101章的 $E_\alpha(-zt^\alpha)$；其零点附近首个非恒定项是 $-zt^\alpha/\Gamma(1+\alpha)$，并非 $-ct$，所以不可能满足连续标量半群的指数形式。时间随机化通过记忆核改变了时间组合规律，而非仅改变某个固定速度。

## 103.3 Volterra 积分方程

对 $x\in D(A)$，由生成元的半群交换性质 $AT(s)x=T(s)Ax$，且后者范数有界，故可在定义域的图范数下进行 Bochner 积分（$A$ 闭，图范数空间完备），得到 $R_\psi(t)x\in D(A)$ 及

$$
AR_\psi(t)x=R_\psi(t)Ax.
$$

由前节，$r(t)=R_\psi(t)x$ 与 $Ar(t)$ 都连续有界。用势核 $U=U_0$ 的 Laplace 变换 $1/\psi(\lambda)$，以及预解公式中的代数恒等式

$$
(\psi(\lambda)I-A)\widehat r(\lambda)=\frac{\psi(\lambda)}{\lambda}x,
$$

重新整理得

$$
\widehat r(\lambda)=\frac{x}{\lambda}
+\frac1{\psi(\lambda)}\widehat{Ar}(\lambda).
$$

由 Laplace 变换的唯一性（用 $X^*$ 中的泛函化为标量，再利用 Hahn–Banach 分离向量），相应 Volterra 方程为

$$
\boxed{
r(t)=x+\int_{[0,t]}Ar(t-s)\,dU(s).}
$$

积分函数连续：$U$ 有局部可积密度，在紧时间区间和连续 $Ar$ 下可用一致连续性加积分端部的绝对连续性验证。因此变换得到的几乎处处等式也是逐点等式。

还可在自然的指数有界解类中证明唯一性。设两个连续函数在每个时刻都属于 $D(A)$，它们及 $A$ 作用后的函数均连续且范数至多 $Ce^{ct}$，并满足同一 Volterra 方程。取充分大的 $\lambda$，交换 Laplace 积分合法，因为 $U$ 的正变换有限且两解指数有界。由于 $A$ 闭并可在图范数下积分，其差的变换 $\widehat d$ 满足 $(\psi(\lambda)I-A)\widehat d(\lambda)=0$。收缩半群的预解在每个正参数存在，而 $\psi(\lambda)>0$，故 $\widehat d(\lambda)=0$ 对充分大 $\lambda$ 成立。由固定指数倾斜的 Laplace 唯一性及连续性，两解一致。

## 103.4 有界生成元的全阶卷积级数

进一步假设 $A$ 是有界算子（不必再借助生成元图范数），记

$$
V_0(t)=1,\qquad V_j(t)=U^{*j}([0,t]),\quad j\ge1.
$$

因为 $U$ 无原子且有局部可积密度，$V_j$ 局部绝对连续且 $V_j(0)=0$。第102.3节的时钟整数矩正是 $\mathbb EE_t^j=j!V_j(t)$（开闭端点不影响有密度的势卷积幂）。考虑向量级数

$$
r(t)=\sum_{j=0}^\infty V_j(t)A^jx.
$$

对任意固定 $T$，选 $\lambda>0$ 使 $\psi(\lambda)>\|A\|$（无界性保证可选）。由第100章变换，

$$
V_j(t)\le V_j(T)\le e^{\lambda T}\psi(\lambda)^{-j}
$$

对 $j\ge1$ 成立。因此级数在 $[0,T]$ 绝对一致收敛。由于每项 $V_j$ 非减且绝对连续，$V_j'$ 的一阶积分为 $V_j(T)$，从而导数级数的 Bochner $L^1[0,T]$ 范数也绝对可和。于是 $r$ 局部绝对连续，初值为 $x$。

此外，$\ell$ 表示 Lebesgue 测度时 $V_j$ 也可视作 $U^{*j}*1$（常数函数1），故 $U*V_j=V_{j+1}$。利用局部一致收敛与 $U$ 的局部有限性逐项卷积，便得

$$
U*(Ar)=\sum_{j\ge0}V_{j+1} A^{j+1}x=r-x.
$$

所以该级数严格满足 Volterra 方程。由于 $K*U=\ell$（第101章）及 $r(0)=x$，可由局部绝对连续性推出对应广义微分方程

$$
D_\psi r(t)=Ar(t),\qquad r(0)=x
$$

在几乎处处 Bochner 意义下成立：将积分方程与 $K$ 卷积，得到 $K*(r-x)=\ell*(Ar)$，左侧又等于 $\ell*(K*r')$，对累积函数取几乎处处导数即得。

时间变换表达与这个级数一致。因为 $T(s)=e^{sA}$，而 $\eta_t$ 有足够的正指数矩（第102.1节给尾 $\le e^{\lambda t-s\psi(\lambda)}$，选 $\psi(\lambda)>\|A\|$），所以

$$
R_\psi(t)x
=\int e^{sA}x\,\eta_t(ds)
=\sum_{j\ge0}\frac{\mathbb EE_t^j}{j!}A^jx
=\sum_{j\ge0}V_j(t)A^jx.
$$

这还提供不依赖全轴增长条件的局部唯一性证明。任意连续差函数 $d$ 满足 $d=U*Ad$，迭代 $j$ 次给 $d=U^{*j}*A^jd$；在 $[0,T]$ 取范数上界，

$$
\sup_{t\le T}\|d(t)\|
\le \|A\|^jV_j(T)\sup_{t\le T}\|d(t)\|.
$$

选定上面的 $\lambda$，因子趋零，故 $d=0$ 在每个有限区间成立。这说明在有界生成元情形存在唯一局部连续积分解（实际局部绝对连续），不需要额外假设指数有界性。

## 103.5 幂指数模型与算子 Mittag–Leffler

令 $\psi(\lambda)=\lambda^\alpha$，$0<\alpha\le1$。第100章显式给 $U^{*j}(dt)=t^{j\alpha-1}dt/\Gamma(j\alpha)$，故

$$
V_j(t)=\frac{t^{j\alpha}}{\Gamma(1+j\alpha)},\qquad
R_\psi(t)x=\sum_{j=0}^\infty\frac{t^{j\alpha}}{\Gamma(1+j\alpha)}A^jx.
$$

这是有界生成元的算子 Mittag–Leffler 级数，收敛性已经由一般势界证明。当 $\alpha=1$，系数是 $t^j/j!$，恢复 $e^{tA}$；当 $0<\alpha<1$ 且 $A=-zI$，恢复第101章的标量松弛式并满足 $0\le E_\alpha(-zt^\alpha)\le1$。这一统一公式保持了普通时间演化与分数阶记忆演化间的严格联系。对于无界生成元不能直接逐项使用 $A^j x$，因为一般向量未必属于所有幂的定义域；此时应使用第103.1节概率积分和第103.3节的定义域方程。

## 习题

<div data-mb-exercise="ch103-ex01">

证明 $R_\psi(t)$ 为有界收缩算子，并用逆时钟初始行为和势测度区间差证明强连续性。

</div>
<div data-mb-exercise="ch103-ex02">

严格推导算子 Laplace 预解公式，再以标量生成元 $A=-zI$ 检验其与第101章松弛式的一致性。

</div>
<div data-mb-exercise="ch103-ex03">

对 $x\in D(A)$ 证明 $AR_\psi(t)x=R_\psi(t)Ax$，由预解公式推出 Volterra 方程；证明指数有界图范数连续解的唯一性。

</div>
<div data-mb-exercise="ch103-ex04">

对有界生成元证明卷积级数的局部绝对一致收敛与局部绝对连续性，验证积分方程、广义微分方程和不要求指数增长界的局部唯一性。

</div>
<div data-mb-exercise="ch103-ex05">

取 $A=\begin{pmatrix}-2&1\\0&-2\end{pmatrix}$ 作用于 Euclidean 二维空间，验证 $e^{sA}$ 是收缩半群。对 $\psi(\lambda)=\lambda^\alpha$ 导出 $R_\psi(t)$ 的两个非平凡矩阵元素的级数。当 $\alpha=1$ 时核对其普通矩阵指数；当 $0<\alpha<1$ 时说明为何不是普通半群。

</div>

[本章习题解答](SOLUTIONS.md#第一百零三章)
