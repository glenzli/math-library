# 第四十三章　随机分支留下的无穷路径怎样携带测度，并具有确定的分形维数

上一章已经证明每层开放节点的指数增长率在存活时是确定的。但一条深层开放路径以后可能终止，所以不能把所有当前节点当成最终分形的覆盖节点，更不能仅凭计数期望断言 Hausdorff 维数。我们将把每个柱集将来的归一后代数作为质量，从分枝极限的精确恒等式得到一份相容的测度。其二阶矩不只给单柱平均质量，还控制两点长期留在同一柱中的概率，于是能量积分提供严格的维数下界。最后比较真正拥有无穷后代的节点和全部开放节点，求出盒维数。

## 43.1 超度量与随机边界

在全 $b$ 叉序列空间 $K=\{1,\ldots,b\}^{\mathbb N}$ 上，取 $0<r<1$，令不同序列的距离为 $d(x,y)=r^{\ell(x,y)}$，其中 $\ell(x,y)$ 是最长共同前缀的长度，且 $d(x,x)=0$。深度 $n$ 的柱集 $C_w$ 由长度 $n$ 的前缀 $w$ 确定，其直径为 $r^n$。共同前缀满足超度量三角不等式，有限柱分割给出紧空间中的一列越来越细的闭开覆盖。

沿用[第四十二章](42_independent_branching_survival_and_l2_martingale.md)的独立边开放模型，设 $m=bp>1$，定义随机闭集

$$
 F=\{x\in K:\text{每个有限前缀都存活}\}.
$$

它是逐层开放柱并的嵌套交，故为紧集，且非空恰好对应树存活。预测的几何指数为

$$
 s_*=\frac{\log m}{\log(1/r)}.
 \tag{43.1}
$$

我们在几乎处处非空的样本上证明 Hausdorff 维数、上下盒维数均等于这个值。在灭绝样本上 $F=\varnothing$，不把 (43.1) 强行作为空集的维数。

## 43.2 用子树极限分配柱质量

对每个有限词 $w$，忽略到达它以前的边，从该点开始计数其深度 $n$ 的开放后代 $Z_n^{(w)}$。由上一章，

$$
 W_w=\lim_{n\to\infty}\frac{Z_n^{(w)}}{m^n}
$$

几乎处处及在 $L^2$ 中存在。有限词的全体为可数，故可在一个概率一事件上同时采用所有极限及其递推。令 $I_w$ 表示该词从根可达的指标，$\xi_{wi}$ 表示从 $w$ 到 $wi$ 的开放指标。则 $I_{wi}=I_w\xi_{wi}$，且 $W_w=m^{-1}\sum_i\xi_{wi}W_{wi}$。

**命题 43.1（相容随机柱测度）。** 存在有限正 Borel 测度 $\nu$，对所有有限词 $w$ 有

$$
 \nu(C_w)=m^{-|w|}I_w W_w,\qquad
 \nu(K)=W_{\varnothing},\qquad
 \nu(K\setminus F)=0.
 \tag{43.2}
$$

在存活事件上总质量几乎处处严格正。

**证明。** 柱质量非负；由递推，

$$
 \sum_i\nu(C_{wi})=m^{-|w|-1} I_w\sum_i\xi_{wi}W_{wi}
 =m^{-|w|}I_w W_w.
$$

故在有限柱并所成的代数上给出一致的非负有限可加函数；它也是预测度。确实，若一个柱代数元素可写为一族两两不交的非空柱代数元素的可数并，则这些集合构成该紧集的开覆盖，有有限子覆盖，所以只有有限个非空成员。由测度延拓定理得到 Borel 测度，唯一性来自柱生成 Borel σ-代数。不可达柱质量为零；$K\setminus F$ 是全体不可达柱的可数并，于是质量为零。总质量为根柱质量 $W_\varnothing$，存活时为正由定理 42.3 保证。证毕。

$W_w$ 仅依赖 $w$ 之下的边，与过去的指标 $I_w$ 独立；其分布与根极限相同。由于 $\mathbb P(I_w=1)=p^{|w|}$，

$$
 \mathbb E\nu(C_w)=b^{-|w|},\qquad
 \mathbb E\nu(C_w)^2=m^{-2|w|}p^{|w|}\mathbb EW_\varnothing^2.
 \tag{43.3}
$$

这是无条件的期望，包括灭绝样本上的零测度，不能误写成存活条件下的期望。

## 43.3 二阶柱和控制 Hausdorff 维数

对 $s>0$，定义非负扩展值能量 $I_s(\nu)=\iint d(x,y)^{-s}\,d\nu(x)d\nu(y)$，在对角线上 integrand 定为 $+\infty$。离散超度量的核有精确展开

$$
 d(x,y)^{-s}
 =1+\sum_{n\ge1}(r^{-sn}-r^{-s(n-1)})
 {\boldsymbol 1}_{\ell(x,y)\ge n}.
 \tag{43.4}
$$

在异点处是有限望远镜和，同一点处右边发散为无穷。两点共享长度 $n$ 前缀的集合是彼此不交的 $C_w\times C_w$ 之并。

**定理 43.2（能量与 Hausdorff 维数）。** 若 $0<s<s_*$，

$$
 \mathbb EI_s(\nu)=\mathbb EW_\varnothing^2
 \left[1+\sum_{n\ge1}(r^{-sn}-r^{-s(n-1)})m^{-n}\right]<\infty.
 \tag{43.5}
$$

因此条件于存活，$\dim_H F=s_*$ 几乎处处成立。

**证明。** 对 (43.4) 积分并对期望用 Tonelli，再用 (43.3) 得

$$
 \mathbb E\sum_{|w|=n}\nu(C_w)^2
 =b^n m^{-2n}p^n\mathbb EW_\varnothing^2
 =m^{-n}\mathbb EW_\varnothing^2.
$$

将它代回核展开即得到 (43.5)。因 $r^{-s}/m<1$，级数几何收敛，而 $\mathbb EW_\varnothing^2$ 有限。故 $I_s(\nu)$ 几乎处处有限。对于一列有理 $s\uparrow s_*$ 可同时成立。

现在在任一存活且能量有限的样本上证明 Hausdorff 下界，不必假定整份测度有均匀球质量估计。令 $U_s(x)=\int d(x,y)^{-s}\,d\nu(y)$。由于 $\int U_s\,d\nu<\infty$ 且 $\nu(F)>0$，存在有限 $A>0$，使集合 $G=F\cap\{U_s\le A\}$ 有正 $\nu$ 质量。对任何与 $G$ 相交、正直径为 $\delta$ 的集合 $E$，选 $x\in E\cap G$，有 $\nu(E)\le A\delta^s$（对非 Borel 集可改用含它的以 $x$ 为中心半径 $\delta$ 的闭球）。零直径的集合至多一个点，而有限能量排除原子。任何覆盖 $G$ 的可数集合族因而满足 $\sum \operatorname{diam}(E_j)^s\ge\nu(G)/A$。故 $\dim_HF\ge s$，再令 $s\uparrow s_*$ 得下界。

对上界，开放的 $Z_n$ 个柱集覆盖 $F$，其 $u$ 次直径和至多 $Z_n r^{nu}=W_n(mr^u)^n$。当 $u>s_*$，$mr^u<1$；因为 $W_n$ 几乎处处收敛至有限值，直径和趋零。故 $\dim_HF\le s_*$。证毕。

在临界 $s=s_*$，(43.5) 中每项为相同的正常数倍，期望发散。这个现象只说明当前能量的期望不再有限；不能单凭期望发散推出每一存活样本的临界能量都无穷，亦不自动推出临界 Hausdorff 测度的具体值。

## 43.4 盒维数与真正存活的柱

第 $n$ 层实际与 $F$ 相交的柱数记作 $Y_n$。它可以小于 $Z_n$，因为开放节点仍可能在未来灭绝。记 $\theta=1-q>0$ 为单棵子树的存活概率。给定 $\mathcal F_n$，各开放节点以下的边集合互不交，故这些子树的存活事件条件独立，得到

$$
 Y_n\mid\mathcal F_n\sim\operatorname{Bin}(Z_n,\theta).
 \tag{43.6}
$$

**定理 43.3（上下盒维数一致）。** 条件于存活，几乎处处有

$$
 \lim_{n\to\infty}\frac{Y_n}{Z_n}=\theta,\qquad
 \underline{\dim}_B F=\overline{\dim}_B F=s_*.
 \tag{43.7}
$$

**证明。** 当 $Z_n>0$ 时，条件 Chebyshev 不等式给
$\mathbb P(|Y_n/Z_n-\theta|>\varepsilon\mid\mathcal F_n)\le\theta(1-\theta)/(\varepsilon^2Z_n)$。对固定整数 $k\ge1$，考虑事件 $Z_n\ge m^n/k$ 与该偏差同时成立，其概率至多 $k\theta(1-\theta)m^{-n}/\varepsilon^2$，可求和。由 Borel–Cantelli，概率一事件上对每个 $k$ 和每个正有理 $\varepsilon$，此类偏差只能有限次发生。存活时 $W_n\to W>0$，存在某个整数 $k$ 使最终 $Z_n\ge m^n/k$，故 $Y_n/Z_n\to\theta$。

深度 $n$ 的闭球正是深度 $n$ 柱，各球互不交，故 $F$ 的最小 $r^n$ 半径闭球覆盖数为 $Y_n$。由 (42.5) 及上述比值极限，

$$
 \lim_{n\to\infty}\frac{\log Y_n}{n\log(1/r)}
 =\frac{\log m}{\log(1/r)}.
$$

一般小半径夹在两个相邻的 $r^n$ 之间，覆盖数单调，分母比趋于一，因此上下盒维数同时得到相同值。证毕。

若还想在通常 Euclidean 空间看这类随机分形，设 $b$ 个相同比率 $r$ 的相似映射的紧吸引子 $E$ 具有强分离性，即各第一层子集互不交且最小间距 $\delta>0$。序列编码 $\pi:K\to E$ 是双 Lipschitz：共同前缀长 $\ell$ 时，点距至多 $\operatorname{diam}(E)r^\ell$、至少 $\delta r^\ell$。因此以上 Hausdorff 与盒维数传给 $\pi(F)$。在仅有边界相接的构造中不能直接沿用该双 Lipschitz 证明。

中三分 Cantor 集上独立保留左右子段是 $b=2,r=1/3$ 的例子。若 $p>1/2$，条件于存活，其 Hausdorff 和盒维数均为 $\log(2p)/\log3$；当 $p=1$ 恢复通常中三分 Cantor 集，若 $p\le1/2$ 则几乎处处为空。

## 习题

<div data-mb-exercise="ch43-ex01">

**练习 43.1。** 中三分 Cantor 子段独立以概率 $p=3/4$ 保留。求存活概率与存活时的 Hausdorff 维数。

</div>

<div data-mb-exercise="ch43-ex02">

**练习 43.2。** 由 (43.3) 求 $\mathbb E\sum_{|w|=n}\nu(C_w)^2$，并利用上一章的显式方差给出其系数。解释为什么不能把这一公式换成所有开放柱平均分配总质量后再取平方。

</div>

<div data-mb-exercise="ch43-ex03">

**练习 43.3。** 对 $0<s<s_*$ 将 (43.5) 的级数求和。观察所得公式当 $s\uparrow s_*$ 时的变化。

</div>

<div data-mb-exercise="ch43-ex04">

**练习 43.4。** 对 $b=3,r=1/5,p=1$，给出 $\nu$ 在第 $n$ 层每柱的质量，并求 Hausdorff 维数和盒维数。

</div>

<div data-mb-exercise="ch43-ex05">

**练习 43.5。** 若 $m>1$ 但只知道 $Y_n\le Z_n$，能够直接由 (42.5) 得到哪一个盒维数界？为什么求精确维数需要区分 $Y_n,Z_n$？说明 (43.6) 如何填补差距。

</div>
