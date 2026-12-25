# 第三百三十三章　Kronecker 系数、符号扭转与标准表示乘积：同一个对称群的张量积分解，为什么对应对称函数的另一种乘法？

Frobenius 特征映射已经将从两个较小对称群向较大对称群的诱导乘积识别为对称函数的普通乘法，并将不可约表示识别为 Schur 基。另一种同样基本的运算是：给定同一个 $S_n$ 的两个表示，直接取它们的张量积。这个运算不改变总次数，对应的是对称函数上的内乘（Kronecker 乘法）。其一般分解系数比 Littlewood–Richardson 系数复杂，但乘符号表示或标准表示时有特别简洁的组合规则，本章完整推导这两种规则。

## 333.1 从逐点特征标乘积到内乘

设 $U,V$ 是同一个 $S_n$ 的有限维复表示，张量积由对角作用
$$
 g(u\otimes v)=(gu)\otimes(gv)
$$
定义。其特征标为两个特征标逐点相乘：
$$
 \chi_{U\otimes V}(g)=\chi_U(g)\chi_V(g),
$$
因为线性映射张量积的迹等于两个迹的乘积。

沿用[第 331 章 Frobenius 映射](331_frobenius_characteristic_and_induction_product.md)和幂和基，若
$$
 f=\sum_{\nu\vdash n}a_\nu p_\nu,\qquad
 g=\sum_{\nu\vdash n}b_\nu p_\nu,
$$
则其逆像类函数在循环型 $\nu$ 上取值分别为 $z_\nu a_\nu$、$z_\nu b_\nu$。因此两个类函数逐点相乘再取 Frobenius 映射的结果为
$$
 f*g=\sum_{\nu\vdash n}z_\nu a_\nu b_\nu\,p_\nu.
 \tag{333.1}
$$
这是固定次数 $n$ 的双线性内乘。等价地，它在幂和基上的定义为
$$
 p_\mu*p_\nu=\delta_{\mu\nu}z_\nu p_\nu.
$$
特别地，它与普通对称函数乘法 $p_\mu p_\nu=p_{\mu\sqcup\nu}$ 完全不同；后者通常增加次数，而此处两个因子必须具有相同次数。内乘的单位元是 $h_n$，因其 Frobenius 逆像是逐点乘法的单位平凡特征标。

由[第 332 章不可约特征标识别](332_schur_characters_young_rule_and_branching.md)，令 $V^\lambda$ 表示 $S_n$ 中特征映射为 $s_\lambda$ 的不可约表示，则
$$
 s_\lambda*s_\mu
 =\sum_{\nu\vdash n}g_{\lambda\mu\nu}s_\nu
 \tag{333.2}
$$
中的 $g_{\lambda\mu\nu}$ 恰为 $V^\nu$ 在 $V^\lambda\otimes V^\mu$ 中的重数，称为 Kronecker 系数。半单性保证它们均为非负整数。

## 333.2 三重特征标公式

由不可约特征标正交性及式 (331.1)，
$$
 g_{\lambda\mu\nu}
 =\sum_{\tau\vdash n}
 \frac{\chi^\lambda(\tau)\chi^\mu(\tau)
                  \overline{\chi^\nu(\tau)}}{z_\tau}.
$$
对于对称群，共轭类由循环型决定，而一个排列和其逆排列具有同一循环型。因此任意复表示特征标在 $S_n$ 上实际上均取实数（可酉化后 $\chi(g^{-1})=\overline{\chi(g)}$，再用类函数性得到实性）。所以公式可写成
$$
 g_{\lambda\mu\nu}
 =\sum_{\tau\vdash n}
 \frac{\chi^\lambda(\tau)\chi^\mu(\tau)\chi^\nu(\tau)}{z_\tau}.
 \tag{333.3}
$$
右侧三个指标完全对称。由此可见，尽管按定义只有前两个表示张量积，Kronecker 系数事实上在三个划分之间具有全对称性。通过第 328 章的 Murnaghan–Nakayama 规则可计算公式中所有字符值，故式 (333.3) 给一个完整的有限算法；它仍有正负消去，并不自动提供只数正对象的直接组合规则。

例如 $S_3$ 的二维不可约表示 $V^{(2,1)}$ 在循环型 $(1^3),(2,1),(3)$ 上特征标为 $(2,0,-1)$。张量平方的特征标为 $(4,0,1)$。由第 332 章的小特征标表，
$$
 (4,0,1)=(1,1,1)+(2,0,-1)+(1,-1,1).
$$
因此
$$
 V^{(2,1)}\otimes V^{(2,1)}
 \cong V^{(3)}\oplus V^{(2,1)}\oplus V^{(1,1,1)}.
$$
各分量维数相加为四，恰等于二维表示的张量平方维数。

## 333.3 符号表示扭转对应转置划分

令 $\lambda'$ 为 Young 图形沿主对角线转置所得的共轭划分。我们将证明
$$
 V^\lambda\otimes\operatorname{sgn}_n\cong V^{\lambda'}.
 \tag{333.4}
$$
在特征标上乘符号表示就是对循环型 $\tau$ 的字符值乘以 $(-1)^{n-\ell(\tau)}$。因此只需证明转置形状的边带链计数产生这个符号。

先说明一个边带性质。若非空边带有 $k$ 个格，占据 $r$ 行与 $c$ 列，则
$$
 k=r+c-1.
 \tag{333.5}
$$
理由是每个非空行的格形成连续区间，按从上到下的次序，相邻行恰共享一列（否则不连通或存在 $2\times2$ 方块），且各行新增格的左右边界随行号增大均不增。当从顶部开始逐行加入格的列区间时，新行的右端点恰为上一行的左端点；以前各行的左端点皆不比上一行更小，所以它与之前全部行所覆盖的列集合也恰共享这一列。因此总不同列数等于各行格数之和减去 $r-1$，即 $c=k-r+1$。这就给式 (333.5)。

转置保持边连通及不含 $2\times2$ 方块的性质，交换边带占据的行列数，故
$$
 \operatorname{ht}(R')=k-1-\operatorname{ht}(R).
$$
在任一 Murnaghan–Nakayama 边带链中，按循环型 $\tau=(\tau_1,\ldots,\tau_\ell)$ 的长度逐步添加边带。将所有中间划分转置得到对应的转置终点形状的边带链，长度不变，每一步的符号比原符号多乘 $(-1)^{\tau_j-1}$。因此总符号因子为 $(-1)^{\sum_j(\tau_j-1)}=(-1)^{n-\ell(\tau)}$。由边带规则，
$$
 \chi^{\lambda'}(\tau)=(-1)^{n-\ell(\tau)}\chi^\lambda(\tau)
 =\chi^\lambda(\tau)\operatorname{sgn}_n(\tau).
$$
故两表示特征标逐点相同，半单性及特征标正交性给式 (333.4)。

特别地，如果 $\lambda'=\lambda$，那么在任一奇排列处（符号为负一）有 $\chi^\lambda(\tau)=-\chi^\lambda(\tau)$，因此该特征标值必为零。

## 333.4 标准表示与诱导、限制的张量关系

设 $n\ge2$。$S_n$ 在 $n$ 个标号位置上的自然置换表示为 $P_n=\mathbb C^n$。其中全一向量张成一个平凡子表示，而坐标和为零的 $(n-1)$ 维子空间称为标准表示。由 $P_n\cong\operatorname{Ind}_{S_{n-1}}^{S_n}\mathbf1_{n-1}$ 和第 332 章分支规则，
$$
 P_n\cong V^{(n)}\oplus V^{(n-1,1)}.
 \tag{333.6}
$$
所以标准表示确为不可约的 $V^{(n-1,1)}$，维数 $n-1$。

对一般有限群 $G$、子群 $H$ 及 $G$ 的表示 $V$，有一个关键的张量同构
$$
 V\otimes\mathbb C[G/H]\cong
 \operatorname{Ind}_{H}^{G}\operatorname{Res}_{H}^{G}V.
 \tag{333.7}
$$
其中 $\mathbb C[G/H]$ 为左陪集置换表示。

**证明。** 写右侧为 $\mathbb C[G]\otimes_{\mathbb C[H]}V$，令
$$
 g\otimes v\longmapsto gv\otimes[gH].
$$
若将 $gh\otimes v$ 换成 $g\otimes hv$（$h\in H$），两式映成同一点 $ghv\otimes[gH]$，所以它尊重张量积关系并良定义。对任意 $k\in G$，映射将 $kg\otimes v$ 送到 $kgv\otimes[kgH]$，与左侧的对角作用一致，故等变。反向对 $u\otimes[gH]$ 选择代表 $g$，送到 $g\otimes g^{-1}u$；更换为 $gh$ 时，由同一张量关系得 $gh\otimes h^{-1}g^{-1}u=g\otimes g^{-1}u$，故不依赖代表。这是所给映射的逆，证毕。

在 $G=S_n,H=S_{n-1}$ 时，陪集置换表示就是 $P_n$。因此
$$
 V^\lambda\otimes P_n\cong
 \operatorname{Ind}_{S_{n-1}}^{S_n}\operatorname{Res}_{S_{n-1}}^{S_n}V^\lambda.
 \tag{333.8}
$$
右侧只需要先根据分支规则删去一格，再加回一格，便可以求出全部不可约分量。

## 333.5 与标准表示的 Kronecker 系数

对大小 $n$ 的划分 $\lambda$，记
$$
 R(\lambda)=\{\eta:\lambda/\eta\text{ 为一格且 }\eta\text{ 为划分}\}.
$$
这是从 $\lambda$ 的合法角格删除所得的划分集合。利用[第 332 章限制与诱导的分支规则](332_schur_characters_young_rule_and_branching.md)，式 (333.8) 右侧中 $V^\mu$ 的出现次数恰为
$$
 |R(\lambda)\cap R(\mu)|.
$$
这是因为每个共同的大小 $n-1$ 的划分 $\eta$ 恰给一条先删后加的分支路径。由式 (333.6)，式 (333.8) 左侧等于 $V^\lambda\oplus(V^\lambda\otimes V^{(n-1,1)})$，故得到

**定理。**
$$
 g_{(n-1,1),\lambda,\mu}
 =|R(\lambda)\cap R(\mu)|-\delta_{\lambda\mu}.
 \tag{333.9}
$$
求得的是重数而非带符号数；当 $\lambda=\mu$ 时，至少有一个可删除角格，故右侧仍非负。当 $\lambda\ne\mu$ 时，只可能有至多一个共同的前驱划分：若存在，它必等于两者的 Young 图形交集（两者均有 $n$ 个格且不同，若共享一个 $n-1$ 格形状，则交集大小恰为 $n-1$）。因此非对角的系数只能为零或一。

例如 $n=4,\lambda=(3,1)$，可删除后的形状为 $(3)$ 与 $(2,1)$。从 $(3)$ 可添加一格得到 $(4),(3,1)$，从 $(2,1)$ 可得到 $(3,1),(2,2),(2,1,1)$。减去原表示 $V^{(3,1)}$ 的一个拷贝，标准表示张量平方分解为
$$
 V^{(3,1)}\otimes V^{(3,1)}
 \cong V^{(4)}\oplus V^{(3,1)}
               \oplus V^{(2,2)}\oplus V^{(2,1,1)}.
$$
分量维数依次为一、三、二、三，总和九，与原三维标准表示平方维数一致。（$V^{(2,1,1)}$ 与 $V^{(3,1)}$ 互为符号扭转，维数相同。）这给出了一个明确的非平凡 Kronecker 系数计算方法，而一般两个任意形状之间的系数仍需式 (333.3) 或更进一步的结构理论。

## 习题

<div data-mb-exercise="ch333-ex01">

直接计算 $p_{(2,1)}*p_{(2,1)}$ 和 $p_{(3)}*p_{(2,1)}$。将第一个结果与普通乘积 $p_{(2,1)}p_{(2,1)}$ 比较，说明两种乘法的差别。

</div>

<div data-mb-exercise="ch333-ex02">

利用 $S_3$ 的三个不可约特征标表值，核对 $V^{(2,1)}$ 的张量平方恰含三个不可约表示各一次，再用式 (333.9) 独立核对。

</div>

<div data-mb-exercise="ch333-ex03">

说明 $S_4$ 中 $V^{(3,1)}\otimes\operatorname{sgn}_4$ 对应哪个划分，写出 $V^{(3,1)}$ 在全部五个循环型上的特征标值，并计算其符号扭转后的对应取值。

</div>

<div data-mb-exercise="ch333-ex04">

使用式 (333.9) 计算 $S_4$ 的标准表示 $V^{(3,1)}$ 与 $V^{(2,2)}$ 的张量积分解，并核对维数。

</div>

<div data-mb-exercise="ch333-ex05">

若 $\lambda$ 是一个自共轭划分，证明其不可约特征标在每个奇排列处取值零。对 $\lambda=(2,2)$，分别利用该结论、边带规则核对在循环型 $(2,1,1)$ 与 $(4)$ 上的取值。

</div>
