# 第七章　极小极大原理与 Dirichlet–Neumann 谱夹逼

对于不规则区域，直接求解全部本征函数通常较困难。切割区域并在新切口施加 Dirichlet 条件会限制变分空间，而允许各子区域独立满足 Neumann 条件则放宽变分空间。本章利用极小极大原理比较谱计数，建立 Dirichlet–Neumann 夹逼。

要把这句话变成计数不等式，关键是换个问题：给定能量门槛，最多能找出多少个独立方向，使它们的**每一个线性组合**都不越过门槛？这个要求比逐个检查选定的向量更强，也恰好数出了原来谱表上的项数。

## 7.1 Rayleigh 商与极小极大原理

沿用定义 6.1：对非空有界开集 $\Omega$ 和 $B\in\{\mathrm D,\mathrm N\}$，$V_B(\Omega)$ 分别取 $H^1_0(\Omega)$ 和 $H^1(\Omega)$，$a_\Omega(u,v)=\int_\Omega\nabla u\cdot\nabla v\,dx$。本节先假定所用的嵌入 $V_B(\Omega)\hookrightarrow L^2(\Omega)$ 是紧的。对非零 $u\in V_B(\Omega)$，记 Rayleigh 商为
$$
\mathcal R_\Omega(u)=\frac{a_\Omega(u,u)}{\|u\|_{L^2(\Omega)}^2}.
$$

**引理 7.1（形式域中的谱展开）。** 设 $(e_j)_{j\ge1}$ 是第 6.1 节的 $L^2$ 正交归一特征函数基，$(\lambda_j)_{j\ge1}$ 是对应的非降谱表。对任意 $u\in V_B(\Omega)$，
$$
a_\Omega(u,u)=\sum_{j\ge1}\lambda_j |(u,e_j)_\Omega|^2. \tag{7.1}
$$

**证明。** 令 $b(u,v)=a_\Omega(u,v)+(u,v)_\Omega$，其范数就是 $H^1$ 范数。由弱特征方程，$b(e_j,v)=(1+\lambda_j)(e_j,v)_\Omega$ 对任意 $v\in V_B(\Omega)$ 成立。因此 $e_j/\sqrt{1+\lambda_j}$ 是形式域中关于 $b$ 的正交归一组。若 $u$ 在 $b$ 内积下垂直于全组，则它在 $L^2$ 下也垂直于每个 $e_j$，故 $u=0$。所以这是 $b$ 内积下的一组完备基。对 $b$ 和 $L^2$ 分别使用 Parseval 恒等式并相减，得式（7.1）。

这里用到第 6.1 节的紧自伴谱输入。也可以从《泛函分析》定理 13.4 直接得到它：对 $f\in L^2$，用 Hilbert 空间的 Riesz 表示在形式域中解 $b(w,v)=(f,v)_\Omega$，再把 $w$ 视为 $L^2$ 函数，记作 $Kf$。从 $\|w\|_b\le\|f\|_2$ 和紧嵌入可知 $K$ 紧；用两个解相互测试可知 $K$ 自伴、非负。若 $Kf=0$，则 $w=0$，所以 $f$ 垂直于稠密的形式域，必有 $f=0$。因此紧自伴谱定理给出全空间的正交特征基。对 $Ke=\mu e$、$\mu>0$，有 $e\in V_B(\Omega)$ 且 $b(e,v)=\mu^{-1}(e,v)_\Omega$，对应原形式的特征值 $\lambda=\mu^{-1}-1$。

**定理 7.2（变分计数与极小极大）。** 在上述紧嵌入的假设下，对每个实阈值 $\Lambda$，
$$
N_\Omega^B(\Lambda)=
\max\left\{\dim E:\ E\subseteq V_B(\Omega)\text{ 为线性子空间},\
a_\Omega(u,u)\le\Lambda\|u\|_2^2\text{ 对每个 }u\in E\right\}. \tag{7.2}
$$
零子空间也允许参与比较。对每个整数 $k\ge1$，
$$
\lambda_k^B(\Omega)=
\inf_{\substack{E\subseteq V_B(\Omega)\\\dim E=k}}
\ \sup_{u\in E\setminus\{0\}}\mathcal R_\Omega(u). \tag{7.3}
$$

**证明。** 写 $m=N_\Omega^B(\Lambda)$。前 $m$ 个特征函数的张成空间满足式（7.2）中的不等式，因为其每个元素的能量由式（7.1）计算，只用到不超过 $\Lambda$ 的特征值。若另有子空间的维数超过 $m$，可在其中找到非零 $u$ 垂直于这 $m$ 个特征函数：在该空间选取 $m+1$ 个独立向量，正交条件只给出 $m$ 个齐次线性约束。对这个 $u$，式（7.1）给出 $\mathcal R_\Omega(u)\ge\lambda_{m+1}>\Lambda$，矛盾。这也覆盖 $m=0$ 的情形，并解释了为什么恰在阈值上的特征值要计入。

在式（7.3）中，取前 $k$ 个特征函数的张成空间，上确界为 $\lambda_k$。任一 $k$ 维子空间里都有非零向量垂直于前 $k-1$ 个特征函数，故上确界至少为 $\lambda_k$。所以两边相等；重数并不影响这一论证。

## 7.2 Dirichlet 谱的区域单调性

**命题 7.3（Dirichlet 零延拓与单调性）。** 设 $U\subseteq\Omega\subset\mathbb R^d$ 都是非空有界开集。把 $u\in H^1_0(U)$ 在 $U$ 外置零，给出从 $H^1_0(U)$ 到 $H^1_0(\Omega)$ 的线性嵌入，保持 $L^2$ 范数和能量。任意非空有界开集 $\Omega$ 的 Dirichlet 形式域到 $L^2(\Omega)$ 都紧嵌入，并且对任意 $\Lambda\in\mathbb R$，
$$
N_U^{\mathrm D}(\Lambda)\le N_\Omega^{\mathrm D}(\Lambda).
$$
若 $H^1(\Omega)\hookrightarrow L^2(\Omega)$ 也紧，则同一区域上 $N_\Omega^{\mathrm D}(\Lambda)\le N_\Omega^{\mathrm N}(\Lambda)$。

**证明。** 先对 $u\in C_c^\infty(U)$ 作零延拓。其支撑与 $U$ 外部相离，延拓仍是 $\Omega$ 中紧支撑的光滑函数，积分不变；同样也可直接延拓到 $\mathbb R^d$。对一般 $u$ 用 $H^1_0(U)$ 的逼近列取极限，保留这两个等式。该全空间延拓连同弱梯度在 $U$ 外几乎处处为零，因为逼近列都有这个性质。

把有界的 $\Omega$ 放进一个更大的立方体，由零延拓，$H^1_0(\Omega)$ 中的有界列给出立方体上有界的 $H^1$ 列。第 6.1 节的立方体 Rellich 紧嵌入（也是《偏微分方程》定理 10.5 的情形）给出在立方体 $L^2$ 中收敛的子列；限制回 $\Omega$ 后仍在 $L^2(\Omega)$ 中收敛。最后，通过零延拓，$U$ 上满足能量门槛的线性空间可等维地放进 $\Omega$。用式（7.2）即得第一个计数不等式。同一区域上则直接用 $H^1_0(\Omega)\subseteq H^1(\Omega)$ 得到第二个。

不能把这条跨区域单调性直接换成 Neumann 条件：一个函数在 $U$ 边界上可以有非零值，零延拓以后可能在 $\Omega$ 内产生跳跃，并不属于 $H^1(\Omega)$。练习 7.3 会给出两个方向都可能失败的计数比较。

## 7.3 Dirichlet–Neumann 分割夹逼

**定理 7.4（Dirichlet–Neumann 夹逼）。** 设 $U_1,\ldots,U_m$ 是有界开集 $\Omega$ 内两两不交的非空开子集。则对任意实阈值，
$$
\sum_{j=1}^m N_{U_j}^{\mathrm D}(\Lambda)\le N_\Omega^{\mathrm D}(\Lambda). \tag{7.4}
$$
若另外有 $|\Omega\setminus\bigcup_j U_j|=0$，且每个 $H^1(U_j)\hookrightarrow L^2(U_j)$ 紧，则 $H^1(\Omega)\hookrightarrow L^2(\Omega)$ 也紧，并且
$$
\sum_{j=1}^m N_{U_j}^{\mathrm D}(\Lambda)
\le N_\Omega^{\mathrm D}(\Lambda)
\le N_\Omega^{\mathrm N}(\Lambda)
\le \sum_{j=1}^m N_{U_j}^{\mathrm N}(\Lambda). \tag{7.5}
$$

**证明。** 对每个 $U_j$，取其中阈值以下（包括等于阈值）的 Dirichlet 特征函数张成的空间。按命题 7.3 零延拓到 $\Omega$。不同小块不交，延拓后的函数及其梯度在各自小块外几乎处处为零，所以来自不同小块的向量在质量和能量内积下都正交。把这些空间相加，维数相加，且能量门槛对任意线性组合仍成立。用定理 7.2 得式（7.4），不必要求小块盖满原区域。

在另加的覆盖条件下，限制映射 $u\mapsto(u|_{U_j})_{j=1}^m$ 把 $H^1(\Omega)$ 注入有限直和 $\bigoplus_j H^1(U_j)$，并保持质量与能量的平方和。限制保持弱导数，因为紧支撑在 $U_j$ 内的测试函数也能作为 $\Omega$ 内的测试函数；积分恰好相加，因为剩余部分为零测集。于是 $H^1(\Omega)$ 的有界列可在每块上依次取 $L^2$ 收敛子列，最后得到在 $L^2(\Omega)$ 中收敛的子列。每块的 Neumann 谱基在各块直和中合起来是一组谱基，故该直和的计数是各块计数之和。在直和中用式（7.2）的同一证明比较维数，便得到式（7.5）的最后一项；中间不等式来自命题 7.3。

这样，界面上施加零值是增加约束。在上界一侧，不再要求小块上的函数跨界面接起来，是放松约束；并不是说原振型的法向导数恰好在切口处为零。后者混淆了“可用测试空间”与“已经求出的振型”。

**例题 7.5（同一切口给出两个不同的数）。** 把 $I=(0,3)$ 在 $1$ 处切开，用长度为 $1$ 和 $2$ 的子区间作夹逼，在 $\Lambda=4\pi^2/9$ 处分别求上下界，并核对原区间的 Dirichlet 计数。

**解。** 第一章给出长度为 $L$ 的区间在阈值 $\Lambda\ge0$ 处的计数：Dirichlet 是 $\lfloor L\sqrt{\Lambda}/\pi\rfloor$，Neumann 多一个零模态。这里 $\sqrt\Lambda/\pi=2/3$，所以两个小区间的 Dirichlet 计数分别为 $0$ 和 $1$，Neumann 计数分别为 $1$ 和 $2$。夹逼给出 $1\le N_I^{\mathrm D}(\Lambda)\le3$。原区间长度为 $3$，实际计数是 $\lfloor 3(2/3)\rfloor=2$，第二个特征值恰好等于阈值。这两边都不必取等；它们的价值是可以只用小块的谱来控制未知的原谱。

## 习题

[查看本章题解](SOLUTIONS.md#第七章)

<div data-mb-exercise="ch07-ex01">

**练习 7.1**　在定理 7.2 的假设下，证明与式（7.3）对偶的公式
$$
\lambda_k^B(\Omega)=
\sup_{\substack{F\subseteq L^2(\Omega)\\\dim F=k-1}}
\ \inf_{\substack{u\in V_B(\Omega)\setminus\{0\}\\u\perp F}}
\mathcal R_\Omega(u).
$$
说明为什么 $F$ 不必包含在形式域里。

</div>

<div data-mb-exercise="ch07-ex02">

**练习 7.2**　把长度为 $L>0$ 的区间均分成 $m\ge2$ 个小区间。对所有 $\Lambda\ge0$ 写出式（7.5）对原 Dirichlet 计数的上下界。求实际计数减去下界所能取到的全部值，以及上界减去实际计数所能取到的全部值。

</div>

<div data-mb-exercise="ch07-ex03">

**练习 7.3**　在 $U=(0,1)\cup(2,3)\subset V=(0,3)$ 上比较 Neumann 计数，分别求 $\Lambda=0$ 和 $\Lambda=4\pi^2/9$ 时的 $N_U^{\mathrm N}(\Lambda),N_V^{\mathrm N}(\Lambda)$。这两个阈值对跨区域的 Neumann 单调性分别说明什么？

</div>

<div data-mb-exercise="ch07-ex04">

**练习 7.4**　令 $R=(0,2)\times(0,1)$，$G=R\setminus(\{1\}\times(0,1))$。两者面积相同。求 $\Lambda=5\pi^2/4$ 与 $2\pi^2$ 时 $N_R^{\mathrm D}(\Lambda)$ 和 $N_G^{\mathrm D}(\Lambda)$。为何这里不能仅按“两个开集相差一个零测集”判定 Dirichlet 谱相同？

</div>

<div data-mb-exercise="ch07-ex05">

**练习 7.5**　把一个区间 $I$ 切成 $m$ 个小区间，最长小区间的长度为 $L_*$。证明若 $u\in H^1(I)$ 在每个小区间上的积分都为零，则 $\int_I|u'|^2\ge(\pi/L_*)^2\int_I|u|^2$。不用直接数整段区间的特征值，推出 $0\le\Lambda<(\pi/L_*)^2$ 时 $N_I^{\mathrm N}(\Lambda)\le m$。当门槛正好等于 $(\pi/L_*)^2$ 时，这个计数结论一般还成立吗？

</div>
