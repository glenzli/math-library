# 习题解答

## 第一章

<div data-mb-solution="answer-compact-lie-01-two-characters" data-mb-for="compact-lie-01-two-characters">

**1.1。** $\ker\rho_1=\{1,-1\}\times S^1$，$\ker\rho_2=\{(z,z^{-1}):z\in S^1\}$，故公共核是 $\{(1,1),(-1,-1)\}$。给定 $(a,b)\in S^1\times S^1$，取 $z\in S^1$ 使 $z^2=a$，再令 $w=z^{-1}b$，则 $p_{\{\rho_1,\rho_2\}}(z,w)=(a,b)$。所以像是整个 $S^1\times S^1$。加入 $\rho_3(z,w)=z$ 后，公共核里的元素还须满足 $z=1$，故只剩 $(1,1)$。

</div>

<div data-mb-solution="answer-compact-lie-01-separate-compact-sets" data-mb-for="compact-lie-01-separate-compact-sets">

**1.2。** 对每个 $(a,b)\in A\times B$，有 $b^{-1}a\ne e$，故点分离给出某个 $\rho$ 满足 $\rho(a)\ne\rho(b)$。这样的不等式在 $A\times B$ 内定义开集，因为矩阵空间 Hausdorff。$A\times B$ 紧，取有限子覆盖，并把对应表示组成 $F$。若 $p_F(a)=p_F(b)$，则这些表示没有一个能分开 $(a,b)$，和覆盖矛盾，故两像不交。

给 $K_F$ 取例如由各个矩阵坐标上的欧氏范数产生的距离。两个像都紧，故距离函数在 $p_F(A)\times p_F(B)$ 上取到最小值 $\delta$。两像不交保证 $\delta>0$。取分别到两像距离小于 $\delta/3$ 的开集，它们就是所需的不交开邻域。

</div>

<div data-mb-solution="answer-compact-lie-01-closed-subgroup-limit" data-mb-for="compact-lie-01-closed-subgroup-limit">

**1.3。** $H$ 闭于紧群 $G$，故紧。对 $F\subseteq E$，投影 $\pi_{EF}$ 把 $p_E(h)$ 送到 $p_F(h)$，所以限制为到 $p_F(H)$ 的连续满同态。由原群的点分离，$h\mapsto(p_F(h))_F$ 连续且单射。给定相容坐标 $(k_F)$，令 $C_F=\{h\in H:p_F(h)=k_F\}$。由 $k_F\in p_F(H)$ 知 $C_F$ 非空，又由目标 Hausdorff 知它闭于 $H$。对任意有限多层，取它们的并为 $E$，相容性给出 $C_E$ 包含于这些纤维的交。故全部纤维在紧空间 $H$ 中有公共元素，得到满射。这个连续双射的目标 Hausdorff，所以是同胚，同时它保群运算。

</div>

<div data-mb-solution="answer-compact-lie-01-uncountable-product" data-mb-for="compact-lie-01-uncountable-product">

**1.4。** 若有可数单位元邻域基 $(U_n)$，每个 $U_n$ 中可取一个只限制有限坐标 $J_n$ 的基本开邻域 $V_n$。$\bigcup_nJ_n$ 可数，选一个 $i_0\in I$ 不在其中。每个 $V_n$ 都包含只在第 $i_0$ 坐标变化的整个圆周子群。但限制第 $i_0$ 坐标在一段真开弧内的单位邻域 $W$ 不包含这个子群。因此没有 $U_n$ 能包含在 $W$ 内，与邻域基的假设矛盾。

紧矩阵李群作为有限维矩阵空间的子空间有可数开基。由有限坐标限制构成的可数族给出可数个这类空间之积的可数开基，子空间也有可数开基。因此这种可数逆极限第一可数，不能与题中的积群同胚。

</div>

<div data-mb-solution="answer-compact-lie-01-abelian-characters" data-mb-for="compact-lie-01-abelian-characters">

**1.5。** 表示像由两两交换的酉算子组成。若都是标量，任一酉基都适用。否则，以某个非标量酉算子的正交特征空间分解表示空间。所有其他算子都与该算子交换，因而各自保持每个特征空间，限制后仍为酉算子且互相交换。各特征空间的维数都较小，对维数归纳，在每一项里取共同酉特征基，合并后就是所求的基。

在共同特征基下，每条对角线坐标随 $g$ 给出连续同态 $G\to S^1$。对任意 $g\ne e$，先用外部输入 1.A 取 $\rho(g)\ne I$ 的表示，再同时对角化。至少一个对角值不等于 $1$，故相应特征标分开 $g$ 与 $e$。对任意两点使用它们的商元素即可得到点分离。

</div>

## 第二章

<div data-mb-solution="answer-compact-lie-02-unitary-ball" data-mb-for="compact-lie-02-unitary-ball">

**2.1。** 设 $A\ne I$。酉矩阵可对角化，故有不同于 $1$ 的特征值 $e^{i\theta}$，取 $0<|\theta|\leq\pi$。若 $|\theta|\geq\pi/3$，取 $m=1$。否则取 $m$ 为使 $m|\theta|\geq\pi/3$ 的最小正整数，此时 $m|\theta|<2\pi/3$。两种情形都满足 $\pi/3\leq m|\theta|\leq\pi$，因而 $|e^{im\theta}-1|=2\sin(m|\theta|/2)\geq1$。在一个单位特征向量上作用可知 $\lVert A^m-I\rVert_{\mathrm{op}}\geq1$。所以任何含 $A$ 的子群都不会全部留在所给的开邻域里。

</div>

<div data-mb-solution="answer-compact-lie-02-product-nss" data-mb-for="compact-lie-02-product-nss">

**2.2。** 若积群有 NSS 邻域，将它限制到只允许第 $i$ 个坐标变化的子群，就给出 $G_i$ 的 NSS 邻域。若无限多个 $G_i$ 非平凡，任何积群的单位邻域都含只限制有限坐标的基本邻域，因而含有某个非平凡的未限制因子作为子群。这排除了积群的 NSS 性质。

反过来，若仅有有限个非平凡因子，且各自无小子群，就在每个这类因子中取一个 NSS 邻域，并取其有限积，对平凡因子取全空间。若某个子群在这个积邻域内，它在每个因子内的投影都是留在相应邻域里的子群，故都平凡，于是原子群也平凡。

</div>

<div data-mb-solution="answer-compact-lie-02-infinite-torus-character" data-mb-for="compact-lie-02-infinite-torus-character">

**2.3。** 由例 2.5，$\chi$ 经有限坐标集 $J$ 的投影因子化。有限积中的每个元素都是各个单坐标元素的积，故只需说明连续同态 $\psi:S^1\to S^1$ 是整数幂。

令 $g(t)=\psi(e^{it})$，这是从 $\mathbb R$ 到 $S^1$ 的连续同态。取 $\delta>0$，使 $|t|<\delta$ 时 $g(t)$ 可取连续辐角 $a(t)\in(-\pi/4,\pi/4)$，并有 $a(0)=0$。若 $s,t,s+t$ 都属于 $(-\delta,\delta)$，则 $a(s+t)-a(s)-a(t)$ 是 $2\pi$ 的整数倍，且绝对值小于 $3\pi/4$，故为零。固定 $t_0\in(0,\delta)$。先按正整数分割 $t_0$，再按整数相加，必要时用 $a(-t)=-a(t)$，可得 $a(qt_0)=q a(t_0)$ 对 $|qt_0|<\delta$ 的有理 $q$ 成立。每一次相加的中间值都能取在 $0$ 与最终值之间。由连续性，$a(t)=ct$ 在该小区间成立，其中 $c=a(t_0)/t_0$。

对任意 $t$，取正整数 $m$ 使 $|t|/m<\delta$。于是 $g(t)=g(t/m)^m=e^{ict}$。由于 $g(2\pi)=1$，$c$ 为整数。所以 $\psi(z)=z^c$。应用于各单坐标同态，得到 $\chi((z_j))=\prod_{j\in J}z_j^{m_j}$。

</div>

<div data-mb-solution="answer-compact-lie-02-p-adic-characters" data-mb-for="compact-lie-02-p-adic-characters">

**2.4。** 对连续同态 $\chi:\mathbb Z_p\to S^1$，取圆周的 NSS 邻域 $W$。$\chi^{-1}(W)$ 含一个只限制有限坐标的单位元基本邻域。取 $n\geq1$ 不小于任何受限制的坐标指标。第 $n$ 层投影 $\pi_n$ 为零的元素在每个较早坐标也为零，所以 $\ker\pi_n\subseteq\chi^{-1}(W)$。$\chi(\ker\pi_n)$ 是 $W$ 中的子群，故为平凡群。由此 $\chi$ 经 $\pi_n$ 因子化。每个第 $n$ 层余数都可取一个普通整数代表，并用它在所有模数下的余数构成相容序列，故 $\pi_n$ 满射。

有限循环群 $\mathbb Z/p^n\mathbb Z$ 的同态到 $S^1$ 由 $1$ 的像确定，而该像的 $p^n$ 次幂必须为 $1$。因此存在整数 $k$，使

$$
\chi(x)=\exp(2\pi i\, k a/p^n)
\qquad\text{当 } a \text{ 代表 }\pi_n(x)\text{ 时}.
$$

更换 $a$ 的整数代表只给指数加上 $2\pi i$ 的整数倍。反过来，此式经有限离散商定义连续同态。

</div>

<div data-mb-solution="answer-compact-lie-02-common-stage" data-mb-for="compact-lie-02-common-stage">

**2.5。** 记 $D=F\cup E$。由命题 1.1，

$$
\alpha\,\pi_{DF}\,p_D=\alpha\,p_F=f=\beta\,p_E=\beta\,\pi_{DE}\,p_D .
$$

由于 $p_D:G\to K_D$ 是满射，可从右边消去它，得 $\alpha\,\pi_{DF}=\beta\,\pi_{DE}$。反过来，把这两个相等的映射预复合 $p_D$，再用 $\pi_{DF}p_D=p_F$、$\pi_{DE}p_D=p_E$，就得 $\alpha p_F=\beta p_E$。

</div>
