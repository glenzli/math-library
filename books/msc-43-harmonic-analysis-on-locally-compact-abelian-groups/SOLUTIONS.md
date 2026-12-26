# 习题解答

## 第一章　换一个原点以后怎样积分

<div data-mb-solution="sol-lca-01-product-measure" data-mb-for="lca-01-product-measure">

**1.1** 对 Borel 集，每个切片是 Borel 集。定义式是各切片 Lebesgue 测度的可数和，因此给出 Borel 测度。平移 $(a,k)$ 后，编号 $n$ 的切片是原来编号 $n-k$ 的切片加 $a$。求和换指标与 Lebesgue 测度平移不变给出 $\mu$ 平移不变。紧集在第二坐标投影有限，在第一坐标投影有界，故其测度有限。

有限多个切片上的紧子集拼成原集合的紧子集，并可由 Lebesgue 内正则性逼近这些切片的和，再让所选切片数增大，得到内正则性。若集合测度有限，在每个切片上选开上包，令各开包的误差总和小于 $\varepsilon$，它们与各自离散坐标的乘积之并是所需开上包。若集合测度无穷，任一上包测度也无穷。最后 $[-1,1]\times\{-1,0,1\}$ 的三个切片皆长 $2$，故测度为 $6$。所需归一化为 $\mu/6$，由定理 1.1 唯一。

</div>

<div data-mb-solution="sol-lca-01-point-mass" data-mb-for="lca-01-point-mass">

**1.2** 所有单点由平移互相送达，故有相同的质量 $c$。如果 $G$ 非离散，每个非空开集都无限。否则从有限非空开集去掉除某一点外的全部点，便得到开单点，进而每个单点都开。取有紧闭包的非空开集，可从中取任意多不同点，而闭包的有限测度控制这些点的总质量 $Nc$，所以 $c=0$。

如果 $G$ 离散，可数基保证 $G$ 可数。单点是非空开集，且为紧集，故 $0<c<\infty$。任何 Borel 集都是其中单点的可数不交并，测度就是其基数乘 $c$。

</div>

<div data-mb-solution="sol-lca-01-rotated-arc" data-mb-for="lca-01-rotated-arc">

**1.3** 在标准代表区间 $[0,1)$ 中，弧的像由 $[3/4,1)$ 和 $[0,1/4)$ 组成，总长度为 $1/2$。对于第二问，

$$
\int_{\mathbb T}\cos^2(2\pi x)\,dm(x)
=\frac12\int_0^1(1+\cos(4\pi x))\,dx=\frac12.
$$

任意实数 $a$ 的平移在圆周上就是平移 $[a]$。Haar 不变性给出 $\cos^2(2\pi(x+a))$ 和原函数的积分相同。

</div>

<div data-mb-solution="sol-lca-01-single-translation" data-mb-for="lca-01-single-translation">

**1.4** 当 $\alpha=a/q$ 且分数既约，连续 $q$ 项遍历所有 $[j/q]$。把 $N$ 项分成长度为 $q$ 的完整段和不足一段的余项，最后一段的贡献至多 $(q-1)\|f\|_\infty/N$，极限为 $q^{-1}\sum_{j=0}^{q-1}f([j/q])$。

现设 $\alpha$ 无理。将 $[0,1)$ 分成 $M$ 个等长半开区间。$0,\alpha,\ldots,M\alpha$ 的分数部分互不相同，至少有两个落入同一区间。把它们较大者减较小者，得到 $0<\delta<1/M$，且 $[\delta]$ 属于整数倍 $[\alpha]$ 构成的子群。任意 $t\in[0,1)$ 可用 $\lfloor t/\delta\rfloor\delta$ 在误差 $\delta$ 内逼近，故该子群稠密。

序列 $L_N$ 的每个子列都有一个进一步的子列，在所有连续函数上收敛到正线性泛函 $L$。这是定理 1.2 中对可数稠密函数族取对角子列的同一步骤。对固定整数 $\ell$，把 $k$ 换成 $k+\ell$ 时只改动首尾共至多 $2|\ell|$ 项，平均的误差至多 $2|\ell|\|f\|_\infty/N$。因此 $L$ 对所有整数倍 $[\ell\alpha]$ 平移不变，再由稠密性与一致连续性得对任意圆周平移都不变。$L(1)=1$，Riesz–Markov 和 Haar 概率测度的唯一性给出 $L(f)=\int f\,dm$。若某个 $f$ 的原序列不趋于此值，就有一个与该值保持正距离的子列，和其进一步子列的极限矛盾。因此整个序列都收敛。

</div>

<div data-mb-solution="sol-lca-01-finite-total-mass" data-mb-for="lca-01-finite-total-mass">

**1.5** 若 $G$ 紧，Haar 测度在紧集上有限的条件已经给出 $\mu(G)<\infty$。若 $G$ 非紧，取有紧闭包的非空开集 $U$。已选 $a_1,\ldots,a_j$ 后，有限并

$$
\bigcup_{i=1}^j(a_i+\overline U-\overline U)
$$

是紧集，不会覆盖 $G$。在其补集中选 $a_{j+1}$。若 $a_{j+1}+U$ 与某个 $a_i+U$ 相交，则两边各有一个 $U$ 中元素给出相同平移点，从而 $a_{j+1}\in a_i+\overline U-\overline U$，矛盾。于是可递归得到无限多个两两不交的平移，每一个都具有正质量 $\mu(U)$。它们的并质量无穷，故 $\mu(G)=\infty$。

</div>

## 第二章　平移可以被哪些频率辨认

<div data-mb-solution="sol-lca-02-cylinder-line" data-mb-for="lca-02-cylinder-line">

**2.1** 映射 $(x,[t])\mapsto[t-\beta x]$ 是到 $\mathbb T$ 的连续同态，其核正是 $H$，故 $H$ 是闭子群。在频率坐标 $(a,n)\in\mathbb R\times\mathbb Z$ 下，特征标限制到 $H$ 后为 $x\mapsto e((a+n\beta)x)$。它在所有 $x$ 上为一当且仅当 $a+n\beta=0$，所以

$$
H^\perp=\{(-n\beta,n):n\in\mathbb Z\}.
$$

</div>

<div data-mb-solution="sol-lca-02-finite-cyclic" data-mb-for="lca-02-finite-cyclic">

**2.2** 特征标由生成元 $[1]$ 的取值 $z$ 决定，且 $z^m=1$。反过来，每个 $m$ 次单位根 $z=e(j/m)$ 都给出良定义的特征标 $\chi_j([k])=e(jk/m)$。两个这样的特征标相同当且仅当 $j$ 模 $m$ 相同，逐点乘法对应指标相加。这个同构在 $m=1$ 时也成立，此时两个群均是单点。对任意 $m$，对偶群在紧开拓扑下是离散的，因为在紧集 $\{[1]\}$ 上评价已将它同胚地识别为一组有限单位根。

</div>

<div data-mb-solution="sol-lca-02-lattice-annihilator" data-mb-for="lca-02-lattice-annihilator">

**2.3** 频率 $a$ 在 $b\mathbb Z$ 上恒为一，当且仅当在生成元 $b$ 上为一，即 $ab\in\mathbb Z$。因此 $(b\mathbb Z)^\perp=b^{-1}\mathbb Z$。再取一次零化子时要求 $e(ax)=1$ 对所有 $a\in b^{-1}\mathbb Z$ 成立，仍只需测试生成元 $a=1/b$，条件是 $x/b\in\mathbb Z$，即 $x\in b\mathbb Z$。对于 $\mathbb Q$，稠密性与连续性给出 $\mathbb Q^\perp=\{0\}$，而每个 $x\in\mathbb R$ 都零化零频率，故第二次所得为 $\mathbb R$。

</div>

<div data-mb-solution="sol-lca-02-quotient-circle" data-mb-for="lca-02-quotient-circle">

**2.4** 圆周上的乘 $m$ 映射 $[t]\mapsto[mt]$ 连续、满射，且核为 $H$。因此它诱导从 $\mathbb T/H$ 到 $\mathbb T$ 的连续双射。前者是紧圆周的连续像，后者 Hausdorff，所以该双射是同胚，群结构也由诱导映射保留。目标圆周的频率 $n$ 经此映射与商映射拉回后，取值 $[t]\mapsto e(nmt)$，故频率由 $n$ 变成 $mn$，像正好是零化子 $m\mathbb Z$。

</div>

<div data-mb-solution="sol-lca-02-extend-integer-character" data-mb-for="lca-02-extend-integer-character">

**2.5** 直线的候选特征标是 $t\mapsto e(at)$。只需在整数的生成元 $1$ 上比较，故延拓条件是 $e(a)=e(\alpha)$，也就是 $a\in\alpha+\mathbb Z$。在定理 2.1 的坐标下，限制映射就是 $\mathbb R\to\mathbb R/\mathbb Z$ 的商映射。若 $U$ 开，像的全原像是 $\bigcup_{k\in\mathbb Z}(U+k)$，仍开，故像在商拓扑下开。

</div>

## 第三章　用越来越细的有限商读出傅里叶系数

<div data-mb-solution="sol-lca-03-subgroup-indicator" data-mb-for="lca-03-subgroup-indicator">

**3.1** 若 $\chi\in\mathcal X_n$，它在 $U_n$ 上恒为一，故系数是 $m(U_n)=2^{-n}$。若 $\chi\notin\mathcal X_n$，则它在 $U_n$ 上非平凡，否则由商群拉回便属于 $\mathcal X_n$。选 $y\in U_n$ 使 $\chi(y)\ne1$，用 $U_n+y=U_n$ 和 Haar 平移不变性，知积分 $I=\int_{U_n}\overline{\chi(x)}\,dm(x)$ 满足 $I=\overline{\chi(y)}I$，故 $I=0$。因此展开确为

$$
2^{-n}\sum_{j=0}^{2^n-1} e(jx_n/2^n).
$$

在 $U_n$ 上，每个被加项等于一。离开 $U_n$ 后，$e(x_n/2^n)$ 是非平凡的 $2^n$ 次单位根，几何和为零，故等式也逐点成立。

</div>

<div data-mb-solution="sol-lca-03-first-visible-level" data-mb-for="lca-03-first-visible-level">

**3.2** $6/16=3/8$ 已化为奇数作分子，最小可见层是 $n=3$。它的阶是 $8$，因为加 $k$ 次恰在 $8$ 整除 $3k$ 时得到整数频率。一般地，将 $j/2^n$ 约成 $a/2^r$，其中 $a$ 为奇数且 $r>0$，或者频率为整数并取 $r=0$。只要 $r>0$，若在第 $s$ 层也出现，就有 $a/2^r-b/2^s\in\mathbb Z$，从而 $s\geq r$。第 $r$ 层的写法已经给出，故 $r$ 最小。恒一特征标在第零层。

</div>

<div data-mb-solution="sol-lca-03-four-point-spectrum" data-mb-for="lca-03-four-point-spectrum">

**3.3** 第 $2$ 层每个陪集质量为 $1/4$。用 $\chi_j(x)=e(jx_2/4)$ 得

$$
\widehat f(\chi_j)=\frac{e(-j/4)+2e(-3j/4)}{4}
=\frac{e(-j/4)}4\bigl(1+2(-1)^j\bigr).
$$

依次为 $3/4,i/4,-3/4,-i/4$。因为 $f$ 是两个第 $2$ 层陪集指标的线性组合，对不属于 $\mathcal X_2$ 的 $\chi$，分别在两个陪集里平移一个取值非一的 $y\in U_2$，可知两项积分均为零。四个非零系数的模平方和是 $(9+1+9+1)/16=5/4$。直接积分也是 $1^2/4+2^2/4=5/4$。

</div>

<div data-mb-solution="sol-lca-03-nested-projections" data-mb-for="lca-03-nested-projections">

**3.4** 若 $n\leq k$，每个粗陪集是若干细陪集的不交并，故 $V_n\subseteq V_k$。$P_k$ 在 $V_n$ 上是恒等映射，从而 $P_kP_n=P_n$。又 $f-P_kf$ 与 $V_k$ 正交，因而与 $V_n$ 正交，故 $P_nP_kf=P_nf$。交换 $n,k$ 得完整结论。若 $f$ 是 $L$-Lipschitz，对 $y\in U_n$ 有 $d(x+y,x)\leq2^{-n}$，所以

$$
|P_nf(x)-f(x)|\leq 2^n\int_{U_n}L\,2^{-n}\,dm(y)=L\,2^{-n}.
$$

</div>

<div data-mb-solution="sol-lca-03-discontinuous-cylinders" data-mb-for="lca-03-discontinuous-cylinders">

**3.5** 每个壳 $U_k\setminus U_{k+1}$ 的质量是 $2^{-k}-2^{-(k+1)}=2^{-(k+1)}$。单点 $0$ 的质量为零，因为它包含于所有 $U_k$ 中。若 $n$ 偶，$P_nf(0)=\sum_{j\geq0}2^{-(2j+1)}=2/3$；若 $n$ 奇，首次取一的壳的编号为 $n+1$，故 $P_nf(0)=\sum_{j\geq0}2^{-(2j+2)}=1/3$。在零点便没有逐点收敛，更不能一致收敛。即使只比较本质上确界，$P_nf$ 在 $U_n$ 上常值，而其中两种取值各占正测度，故一致误差无法趋零。不过 $f$ 有界且定义在概率空间上，属于 $L^2$，所以第三章的投影收敛仍适用。

</div>
